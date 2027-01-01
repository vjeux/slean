//! The rules of the kernel that `oracle kernel-rules` breaks, one that can be wrong alone each (spec 040
//! FR108). A new one comes with its line here, and with cases that meet it in `tests/kernel-fuzz/`.
//!
//! Not here, because no answer changes without them:
//! - `is_def_eq_core`'s full reduction of a closed term compared with `true`: lazy unfolding gets there too, later;
//! - `try_string_lit_expansion`: `String.ofList` is a definition since Lean 4.36's strings, and unfolds before it;
//! - an inductive type's parameters where a constructor's type names it (`is_valid_ind_app`):
//!   `check_uniform_ind_occs` has refused all others;
//! - a check asks for no type that an inference found (`m_infer_type`'s two tables): what a term's type is
//!   inferred of was checked before, or is made of terms that were;
//! - the count of nested calls (`Vk::nested`): no family's limit is one that its cases get to. What the count allows is held to stock Lean's
//!   edge by slean-kernel-lean's `deep_recursion_is_raised_at_lean_s_own_edge`;
//! - the definitions of a block are checked in one session (`Worker::check_decoded`): one that finds itself in another checks those before it again;
//! - the last checks of an inductive type: of the recursors (`check_recursors`) and of what nested types were
//!   replaced in, as Lean's own comment says of the second.

use super::Rule;

pub(super) const RULES: &[Rule] = &[
    Rule {
        name: "a name that is taken",
        by: "declarations of every kind",
        places: &[(
            "nbe/decl.rs",
            "if self.own_taken.contains(&cv.name) || self.decl(cv.name).is_some() {",
            "if (self.own_taken.contains(&cv.name) || self.decl(cv.name).is_some()) && !BROKEN {",
        )],
    },
    Rule {
        name: "a universe parameter given twice",
        by: "declarations of every kind",
        places: &[(
            "nbe/decl.rs",
            "check_duplicated_univ_params(&cv.level_params, |p| self.name_str(p))?;",
            "if !BROKEN { check_duplicated_univ_params(&cv.level_params, |p| self.name_str(p))?; }",
        )],
    },
    Rule {
        name: "a metavariable in a declaration",
        by: "declarations of every kind",
        places: &[(
            "nbe/decl.rs",
            "if node.has_mvar() {",
            "if node.has_mvar() && !BROKEN {",
        )],
    },
    Rule {
        name: "a free variable in a declaration",
        by: "declarations of every kind",
        places: &[(
            "nbe/decl.rs",
            "if node.has_fvar() {",
            "if node.has_fvar() && !BROKEN {",
        )],
    },
    Rule {
        name: "a variable of no binder in a declaration",
        by: "declarations of every kind",
        places: &[(
            "nbe/decl.rs",
            "if node.loose_bvar_range() > 0 {",
            "if node.loose_bvar_range() > 0 && !BROKEN {",
        )],
    },
    Rule {
        name: "the type of a declaration is a type",
        by: "declarations of every kind",
        places: &[(
            "nbe/decl.rs",
            "            None => self.type_expected(tv),",
            r#"            None if BROKEN => Ok(LevelId::ZERO),
            None => self.type_expected(tv),"#,
        )],
    },
    Rule {
        name: "a value has the type it is declared with",
        by: "proofs",
        places: &[(
            "nbe/decl.rs",
            r#"if vt != t && !super::dbg_scope!(self, "value-deq", self.def_eq(vt, t))? {"#,
            r#"if vt != t && !super::dbg_scope!(self, "value-deq", self.def_eq(vt, t))? && !BROKEN {"#,
        )],
    },
    Rule {
        name: "the type of a theorem is a proposition",
        by: "declarations of every kind",
        places: &[(
            "nbe/decl.rs",
            "if !crate::level::LevelOps::normalizes_to_zero(&self.st, l) {",
            "if !crate::level::LevelOps::normalizes_to_zero(&self.st, l) && !BROKEN {",
        )],
    },
    Rule {
        name: "the definitions of a block have one safety",
        by: "declarations of every kind",
        places: &[(
            "nbe/decl.rs",
            "if d.safety != first.safety {",
            "if d.safety != first.safety && !BROKEN {",
        )],
    },
    Rule {
        name: "the definitions of a block have the same universe parameters",
        by: "declarations of every kind",
        places: &[(
            "nbe/decl.rs",
            "if d.cval.level_params != first.cval.level_params {",
            "if d.cval.level_params != first.cval.level_params && !BROKEN {",
        )],
    },
    Rule {
        name: "a block defines a name once",
        by: "declarations of every kind",
        places: &[(
            "nbe/decl.rs",
            "if before.iter().any(|b| b.cval.name == d.cval.name) {",
            "if before.iter().any(|b| b.cval.name == d.cval.name) && !BROKEN {",
        )],
    },
    Rule {
        name: "the types of a block's definitions name none of them",
        by: "declarations of every kind",
        places: &[(
            "nbe/decl.rs",
            "if part == Part::Type { 1 }",
            "if part == Part::Type && !BROKEN { 1 }",
        )],
    },
    Rule {
        name: "a definition of a block that's checked again is so with what was found of those before it",
        by: "histories of one check",
        places: &[(
            "nbe/decl.rs",
            "if k.epoch != block.known_in {",
            "if k.epoch != block.known_in && !BROKEN {",
        )],
    },
    Rule {
        name: "an argument has its function's domain as its type",
        by: "questions about terms whose parts do not fit",
        places: &[(
            "nbe/check.rs",
            "return self.def_eq_inside(at, d, more);",
            "return Ok(self.def_eq_inside(at, d, more)? || BROKEN);",
        )],
    },
    Rule {
        name: "an argument `eagerReduce _ _` is compared by evaluating both types",
        by: "rules met rarely",
        places: &[(
            "nbe/check.rs",
            "if !self.is_eager_reduce_v(a) {",
            "if !self.is_eager_reduce_v(a) || BROKEN {",
        )],
    },
    Rule {
        name: "an argument `eagerReduce _ _` has its function's domain as its type",
        by: "rules met rarely",
        places: &[(
            "nbe/check.rs",
            "        self.eager = saved;\n        r\n",
            "        self.eager = saved;\n        Ok(r? || BROKEN)\n",
        )],
    },
    Rule {
        name: "a constant has as many universe levels as it has parameters",
        by: "questions in an odd context",
        places: &[
            (
                "nbe/infer.rs",
                "if d.cval().level_params.len() != nls {",
                "if d.cval().level_params.len() != nls && !BROKEN {",
            ),
            (
                "nbe/mod.rs",
                "if params.len() != nls {",
                "if params.len() != nls && !BROKEN {",
            ),
        ],
    },
    Rule {
        name: "an unsafe constant in a declaration that is not",
        by: "inductive types",
        places: &[(
            "nbe/infer.rs",
            "if is_unsafe && self.safety != DefinitionSafety::Unsafe {",
            "if is_unsafe && self.safety != DefinitionSafety::Unsafe && !BROKEN {",
        )],
    },
    Rule {
        name: "a partial constant in a safe declaration",
        by: "rules met rarely",
        places: &[(
            "nbe/infer.rs",
            "if partial && self.safety == DefinitionSafety::Safe {",
            "if partial && self.safety == DefinitionSafety::Safe && !BROKEN {",
        )],
    },
    Rule {
        name: "a universe parameter that is not the declaration's",
        by: "declarations of every kind",
        places: &[(
            "nbe/mod.rs",
            "if let Some(p) = crate::level::LevelOps::undef_param(&self.st, l, &self.uparam_names) {",
            r#"if let Some(p) = crate::level::LevelOps::undef_param(&self.st, l, &self.uparam_names)
            && !BROKEN
        {"#,
        )],
    },
    Rule {
        name: "the type of a type is a sort",
        by: "variables of binders",
        places: &[(
            "nbe/infer.rs",
            "Ok((n.tag == Tag::Sort).then_some(LevelId(n.a)))",
            "Ok((n.tag == Tag::Sort).then_some(LevelId(n.a)).or(BROKEN.then_some(LevelId::ZERO)))",
        )],
    },
    Rule {
        name: "a projection names the structure it is of",
        by: "questions about terms whose parts do not fit",
        places: &[(
            "nbe/infer.rs",
            "if i_name != s {",
            "if i_name != s && !BROKEN {",
        )],
    },
    Rule {
        name: "a projection is of a type with one constructor",
        by: "rules met rarely",
        places: &[(
            "nbe/infer.rs",
            r#"if i_val.ctors.len() != 1
"#,
            r#"if i_val.ctors.is_empty()
            || i_val.ctors.len() != 1 && !BROKEN
"#,
        )],
    },
    Rule {
        name: "`K` leaves a proof as it is where an index of its type has a metavariable",
        by: "questions with metavariables",
        places: &[(
            "nbe/whnf.rs",
            "if self.has_a_metavariable(&targs[r.num_params as usize..])? {",
            "if self.has_a_metavariable(&targs[r.num_params as usize..])? && !BROKEN {",
        )],
    },
    Rule {
        name: "a projection of a proof is no data",
        by: "rules met rarely",
        places: &[(
            "nbe/infer.rs",
            r#"        let d = V::of_field(self.node(r).d);
        if is_prop_type && !self.is_prop(d)? {"#,
            r#"        let d = V::of_field(self.node(r).d);
        if is_prop_type && !self.is_prop(d)? && !BROKEN {"#,
        )],
    },
    Rule {
        name: "a projection of a proof has no data before it in its type",
        by: "rules met rarely",
        places: &[(
            "nbe/infer.rs",
            r#"                let d = V::of_field(self.node(r).d);
                if is_prop_type && !self.is_prop(d)? {"#,
            r#"                let d = V::of_field(self.node(r).d);
                if is_prop_type && !self.is_prop(d)? && !BROKEN {"#,
        )],
    },
    Rule {
        name: "the type of a projection names the fields before it as projections",
        by: "equations",
        places: &[(
            "nbe/infer.rs",
            "let p = self.mk_proj(i_name, k, x);",
            r#"let p = match self.proj_field(i_name, k, x) {
                    Some(f) if BROKEN => f,
                    _ => self.mk_proj(i_name, k, x),
                };"#,
        )],
    },
    Rule {
        name: "a type of level zero is a proposition",
        by: "equations",
        places: &[(
            "nbe/infer.rs",
            "Ok(crate::level::LevelOps::normalizes_to_zero(&self.st, l))",
            "Ok(crate::level::LevelOps::normalizes_to_zero(&self.st, l) && !BROKEN)",
        )],
    },
    Rule {
        name: "the type of a lambda's binder is a type",
        by: "variables of binders",
        places: &[(
            "nbe/bind.rs",
            r#"                if self.ensure_sort(s)?.is_none() {
                    return self.type_expected(d);"#,
            r#"                if self.ensure_sort(s)?.is_none() && !BROKEN {
                    return self.type_expected(d);"#,
        )],
    },
    Rule {
        name: "the type of a `let` is a type",
        by: "questions about terms whose parts do not fit",
        places: &[(
            "nbe/bind.rs",
            r#"                if self.ensure_sort(s)?.is_none() {
                    return self.type_expected(tv);"#,
            r#"                if self.ensure_sort(s)?.is_none() && !BROKEN {
                    return self.type_expected(tv);"#,
        )],
    },
    Rule {
        name: "the value of a `let` has its type",
        by: "variables of binders",
        places: &[(
            "nbe/bind.rs",
            "if vt != tv && !self.def_eq(vt, tv)? {",
            "if vt != tv && !self.def_eq(vt, tv)? && !BROKEN {",
        )],
    },
    Rule {
        name: "the types a function type is made of are types",
        by: "variables of binders",
        places: &[(
            "nbe/bind.rs",
            "            None => self.type_expected(t),",
            r#"            None if BROKEN => Ok(LevelId::ZERO),
            None => self.type_expected(t),"#,
        )],
    },
    Rule {
        name: "a function type is in the universe of its domain and its body",
        by: "inductive types",
        places: &[(
            "nbe/bind.rs",
            "            l = crate::level::LevelOps::mk_imax_simp(&mut self.st, u, l);",
            r#"            if !BROKEN {
                l = crate::level::LevelOps::mk_imax_simp(&mut self.st, u, l);
            }"#,
        )],
    },
    Rule {
        name: "the type of a lambda's body is beta-reduced at its head",
        by: "questions",
        places: &[(
            "nbe/bind.rs",
            r#"let t = self.cheap_beta(r?)?;
        self.bind_pi(&chain, t)"#,
            r#"let t = if BROKEN { r? } else { self.cheap_beta(r?)? };
        self.bind_pi(&chain, t)"#,
        )],
    },
    Rule {
        name: "the type of a `let`'s body is beta-reduced at its head",
        by: "rules met rarely",
        places: &[(
            "nbe/bind.rs",
            r#"let t = self.cheap_beta(r?)?;
        self.bind_lets(&lets, t)"#,
            r#"let t = if BROKEN { r? } else { self.cheap_beta(r?)? };
        self.bind_lets(&lets, t)"#,
        )],
    },
    Rule {
        name: "a variable of no binder in a question",
        by: "questions in an odd context",
        places: &[(
            "nbe/infer.rs",
            "if !xs.is_empty() && self.names_any(v, &xs)? {",
            "if !xs.is_empty() && self.names_any(v, &xs)? && !BROKEN {",
        )],
    },
    Rule {
        name: "two binders have equal domains",
        by: "rules met rarely",
        places: &[(
            "nbe/conv.rs",
            "if dt != ds && !self.def_eq(dt, ds)? {",
            "if dt != ds && !self.def_eq(dt, ds)? && !BROKEN {",
        )],
    },
    Rule {
        name: "two sorts have equal levels",
        by: "variables of binders",
        places: &[(
            "nbe/conv.rs",
            "(Tag::Sort, Tag::Sort) => Some(self.level_equiv(LevelId(nt.a), LevelId(ns.a))),",
            r#"(Tag::Sort, Tag::Sort) => {
                Some(BROKEN || self.level_equiv(LevelId(nt.a), LevelId(ns.a)))
            }"#,
        )],
    },
    Rule {
        name: "two literals that are not one are not equal",
        by: "proofs",
        places: &[(
            "nbe/conv.rs",
            "(a, b) if lit(a) && lit(b) => Some(false),",
            "(a, b) if lit(a) && lit(b) => Some(BROKEN),",
        )],
    },
    Rule {
        name: "two terms with metadata around them are equal as the terms are",
        by: "equations",
        places: &[(
            "nbe/conv.rs",
            "(Tag::MData, Tag::MData) => Some(self.def_eq(V::of_field(nt.c), V::of_field(ns.c))?),",
            r#"(Tag::MData, Tag::MData) => {
                Some(!BROKEN && self.def_eq(V::of_field(nt.c), V::of_field(ns.c))?)
            }"#,
        )],
    },
    Rule {
        name: "two uses of a constant have equal universe levels",
        by: "questions about terms whose parts do not fit",
        places: &[(
            "nbe/conv.rs",
            "&& self.levels_equiv(LevelsId(nt.b), LevelsId(ns.b))",
            "&& (BROKEN || self.levels_equiv(LevelsId(nt.b), LevelsId(ns.b)))",
        )],
    },
    Rule {
        name: "two variables are equal when they are one",
        by: "proofs",
        places: &[(
            "nbe/conv.rs",
            "ns.tag == Tag::FVar && nt.a == ns.a {",
            "ns.tag == Tag::FVar && (nt.a == ns.a || BROKEN) {",
        )],
    },
    Rule {
        name: "two projections are of one field",
        by: "proofs",
        places: &[(
            "nbe/conv.rs",
            r#"&& nt.b == ns.b
            && self.lazy_delta_proj("#,
            r#"&& (nt.b == ns.b || BROKEN)
            && self.lazy_delta_proj("#,
        )],
    },
    Rule {
        name: "eta of functions",
        by: "questions in an odd context",
        places: &[(
            "nbe/conv.rs",
            "if self.eta(t_n, s_n)? || self.eta(s_n, t_n)? {",
            "if !BROKEN && (self.eta(t_n, s_n)? || self.eta(s_n, t_n)?) {",
        )],
    },
    Rule {
        name: "a function is compared with its expansion over the domain of its type",
        by: "rules met rarely",
        places: &[(
            "nbe/conv.rs",
            r#"        let d = V::of_field(binder.d);
        // The expansion's own variable"#,
            r#"        let d = if BROKEN { self.dom(t)? } else { V::of_field(binder.d) };
        // The expansion's own variable"#,
        )],
    },
    Rule {
        name: "a lambda is compared with a function's expansion",
        by: "variables of binders",
        places: &[(
            "nbe/conv.rs",
            r#"        self.def_eq(t, expanded)
"#,
            r#"        Ok(self.def_eq(t, expanded)? || BROKEN)
"#,
        )],
    },
    Rule {
        name: "eta of structures",
        by: "questions in an odd context",
        places: &[(
            "nbe/conv.rs",
            "if self.eta_struct(t_n, s_n)? || self.eta_struct(s_n, t_n)? {",
            "if !BROKEN && (self.eta_struct(t_n, s_n)? || self.eta_struct(s_n, t_n)?) {",
        )],
    },
    Rule {
        name: "eta of structures is of structures alone",
        by: "variables of binders",
        places: &[(
            "nbe/conv.rs",
            "|| !self.is_structure(cv.induct)? {",
            "|| !self.is_structure(cv.induct)? && !BROKEN {",
        )],
    },
    Rule {
        name: "eta of structures compares two values of one type",
        by: "questions about terms whose parts do not fit",
        places: &[(
            "nbe/conv.rs",
            "if !self.def_eq(tt, ts)? {",
            "if !self.def_eq(tt, ts)? && !BROKEN {",
        )],
    },
    Rule {
        name: "eta of structures compares each field",
        by: "equations",
        places: &[(
            "nbe/conv.rs",
            "if !self.def_eq(p, a)? {",
            "if !self.def_eq(p, a)? && !BROKEN {",
        )],
    },
    Rule {
        name: "two values of a type without fields are equal",
        by: "proofs",
        places: &[(
            "nbe/conv.rs",
            r#"        self.unit_like(t_n, s_n)
    }"#,
            r#"        Ok(!BROKEN && self.unit_like(t_n, s_n)?)
    }"#,
        )],
    },
    Rule {
        name: "a type whose values are all equal has no fields",
        by: "equations",
        places: &[(
            "nbe/conv.rs",
            "Some(cv) if cv.num_fields == 0 => {}",
            "Some(cv) if cv.num_fields == 0 || BROKEN => {}",
        )],
    },
    Rule {
        name: "two values of types without fields are of one type",
        by: "questions about terms whose parts do not fit",
        places: &[(
            "nbe/conv.rs",
            r#"        self.def_eq_core(t_type, ts)
"#,
            r#"        Ok(self.def_eq_core(t_type, ts)? || BROKEN)
"#,
        )],
    },
    Rule {
        name: "two proofs are of one proposition",
        by: "proofs",
        places: &[(
            "nbe/conv.rs",
            "Ok(Some(self.def_eq(tt, st)?))",
            "Ok(Some(self.def_eq(tt, st)? || BROKEN))",
        )],
    },
    Rule {
        name: "proofs alone are equal without being compared",
        by: "questions with a piece that does not fit",
        places: &[(
            "nbe/conv.rs",
            "if !self.is_prop(tt)? {",
            "if !self.is_prop(tt)? && !BROKEN {",
        )],
    },
    Rule {
        name: "a type at level `imax u v` is no proposition when `v` is not zero",
        by: "proofs",
        places: &[(
            "nbe/conv.rs",
            "LevelView::IMax(_, b) => self.positive_level(b),",
            r#"LevelView::IMax(a, b) => {
                self.positive_level(b) || BROKEN && self.positive_level(a)
            }"#,
        )],
    },
    Rule {
        name: "zero is zero, a literal or `Nat.zero`",
        by: "long terms",
        places: &[(
            "nbe/conv.rs",
            "return Ok(self.builtins().nat.then_some(true));",
            "return Ok((self.builtins().nat && !BROKEN).then_some(true));",
        )],
    },
    Rule {
        name: "two successors have equal predecessors",
        by: "equations",
        places: &[(
            "nbe/conv.rs",
            "Ok(Some(self.def_eq_core(a, b)?))",
            "Ok(Some(self.def_eq_core(a, b)? || BROKEN))",
        )],
    },
    Rule {
        name: "one definition on equal arguments, at equal universe levels",
        by: "rules met rarely",
        places: &[(
            "nbe/conv.rs",
            "if self.levels_equiv(lt, ls) && self.def_eq_args(t, s)? {",
            "if (BROKEN || self.levels_equiv(lt, ls)) && self.def_eq_args(t, s)? {",
        )],
    },
    Rule {
        name: "one definition on equal arguments, each of them",
        by: "equations",
        places: &[(
            "nbe/conv.rs",
            r#"let (a, b) = self.pair(&lists, (t, nt - back), (s, ns - back));
            if !self.def_eq(a, b)? {"#,
            r#"let (a, b) = self.pair(&lists, (t, nt - back), (s, ns - back));
            if !self.def_eq(a, b)? && !BROKEN {"#,
        )],
    },
    Rule {
        name: "one definition on equal arguments, as many",
        by: "rules met rarely",
        places: &[("nbe/conv.rs", "Ok(nt == ns)", "Ok(nt == ns || BROKEN)")],
    },
    Rule {
        name: "the arguments of one definition are compared first when its hints are a height",
        by: "histories of one check",
        places: &[(
            "nbe/conv.rs",
            "if matches!(ht, ReducibilityHints::Regular(_))",
            "if (BROKEN || matches!(ht, ReducibilityHints::Regular(_)))",
        )],
    },
    Rule {
        name: "of two definitions the higher unfolds first",
        by: "rules met rarely",
        places: &[(
            "nbe/conv.rs",
            "match compare_hints(ht, hs) {",
            "match if BROKEN { 0 } else { compare_hints(ht, hs) } {",
        )],
    },
    Rule {
        name: "a projection is reduced before the other side unfolds",
        by: "rules met rarely",
        places: &[(
            "nbe/conv.rs",
            "if let Some(s2) = self.unfold_proj_app(*s_n)? {",
            r#"if let Some(s2) = self.unfold_proj_app(*s_n)?
                    && !BROKEN
                {"#,
        )],
    },
    Rule {
        name: "numbers are computed in a comparison of closed terms alone",
        by: "rules met rarely",
        places: &[(
            "nbe/conv.rs",
            "if self.eager || (!self.open(*t_n) && !self.open(*s_n)) {",
            "if BROKEN || self.eager || (!self.open(*t_n) && !self.open(*s_n)) {",
        )],
    },
    Rule {
        name: "two applications have equal heads",
        by: "equations",
        places: &[(
            "nbe/conv.rs",
            "if !self.def_eq(V::of_field(nt.a), V::of_field(ns.a))? || nt.c != ns.c {",
            "if !self.def_eq(V::of_field(nt.a), V::of_field(ns.a))? && !BROKEN || nt.c != ns.c {",
        )],
    },
    Rule {
        name: "two applications have as many arguments",
        by: "questions",
        places: &[(
            "nbe/conv.rs",
            "|| nt.c != ns.c {",
            "|| nt.c != ns.c && !BROKEN {",
        )],
    },
    Rule {
        name: "two applications have equal arguments",
        by: "proofs",
        places: &[(
            "nbe/conv.rs",
            r#"let (a, b) = self.pair(&lists, (t, i), (s, i));
            if !self.def_eq(a, b)? {"#,
            r#"let (a, b) = self.pair(&lists, (t, i), (s, i));
            if !self.def_eq(a, b)? && !BROKEN {"#,
        )],
    },
    Rule {
        name: "a lambda applied",
        by: "arithmetic",
        places: &[(
            "nbe/whnf.rs",
            r#"                Tag::Lam => {
                    let args = self.args(v);"#,
            r#"                Tag::Lam if !BROKEN => {
                    let args = self.args(v);"#,
        )],
    },
    Rule {
        name: "a `let` at the head",
        by: "questions",
        places: &[(
            "nbe/whnf.rs",
            r#"                Tag::Let | Tag::LetTyped => {
                    on_the_way.extend(k);"#,
            r#"                Tag::Let | Tag::LetTyped if !BROKEN => {
                    on_the_way.extend(k);"#,
        )],
    },
    Rule {
        name: "a variable of a `let` is its value",
        by: "questions in an odd context",
        places: &[(
            "nbe/whnf.rs",
            "Tag::FVar => !self.lctx[n.a as usize].val.is_none(),",
            "Tag::FVar => !self.lctx[n.a as usize].val.is_none() && !BROKEN,",
        )],
    },
    Rule {
        name: "a projection of a constructor is its field",
        by: "equations",
        places: &[(
            "nbe/whnf.rs",
            "self.reduce_proj_core(NameId(hn.a), hn.b, x)?",
            "self.reduce_proj_core(NameId(hn.a), if BROKEN { 0 } else { hn.b }, x)?",
        )],
    },
    Rule {
        name: "a projection of a string literal is one of its constructor",
        by: "questions about terms whose parts do not fit",
        places: &[(
            "nbe/whnf.rs",
            "if self.tag(x) == Tag::Str {",
            "if self.tag(x) == Tag::Str && !BROKEN {",
        )],
    },
    Rule {
        name: "a projection of a constructor of another type stays",
        by: "questions about terms whose parts do not fit",
        places: &[(
            "nbe/eval.rs",
            "&& cv.induct == s",
            "&& (cv.induct == s || BROKEN)",
        )],
    },
    Rule {
        name: "a term reduced in full is found so where it is reduced without unfolding",
        by: "histories of one check",
        places: &[
            (
                "nbe/whnf.rs",
                r#"                let m = self.found_form(k)?;
                if !m.is_none() {
                    return Ok(m);"#,
                r#"                let m = self.found_form(k)?;
                if !m.is_none() && !(BROKEN && cheap) {
                    return Ok(m);"#,
            ),
            (
                "nbe/whnf.rs",
                r#"                if !m.is_none() {
                    break m;"#,
                r#"                if !m.is_none() && !(BROKEN && cheap) {
                    break m;"#,
            ),
        ],
    },
    Rule {
        name: "a side of a comparison has no form kept",
        by: "histories of one check",
        places: &[(
            "nbe/whnf.rs",
            "        if !cheap {",
            "        if !cheap || BROKEN {",
        )],
    },
    Rule {
        name: "an application of a constant has no form kept",
        by: "histories of one check",
        places: &[
            (
                "nbe/whnf.rs",
                "Tag::App => self.tag(V::of_field(n.a)) != Tag::Const,",
                "Tag::App => self.tag(V::of_field(n.a)) != Tag::Const || BROKEN,",
            ),
            (
                "nbe/whnf.rs",
                "                    let r = self.reduce_recursor(v)?;",
                r#"                    if BROKEN {
                        on_the_way.extend(k);
                    }
                    let r = self.reduce_recursor(v)?;"#,
            ),
        ],
    },
    Rule {
        name: "a `let`'s variable has no form kept",
        by: "histories of one check",
        places: &[
            (
                "nbe/whnf.rs",
                "tag => tag != Tag::FVar,",
                "tag => tag != Tag::FVar || BROKEN,",
            ),
            (
                "nbe/whnf.rs",
                "                Tag::FVar => At::Value(self.lctx",
                r#"                Tag::FVar if BROKEN => {
                    on_the_way.extend(k);
                    At::Value(self.lctx[hn.a as usize].val)
                }
                Tag::FVar => At::Value(self.lctx"#,
            ),
        ],
    },
    Rule {
        name: "each term on the way of a reduction has its form kept",
        by: "histories of one check",
        places: &[(
            "nbe/whnf.rs",
            "            for k in on_the_way {",
            "            for k in on_the_way.into_iter().take(if BROKEN { 1 } else { usize::MAX }) {",
        )],
    },
    Rule {
        name: "a definition's value on its arguments is a term on the way",
        by: "histories of one check",
        places: &[(
            "nbe/whnf.rs",
            r#"        Ok(Some(self.applied(f, &args)))
"#,
            r#"        Ok(Some(if BROKEN && self.tag(f) == Tag::Lam {
            self.beta(f, &args)?
        } else {
            self.applied(f, &args)
        }))
"#,
        )],
    },
    Rule {
        name: "a projection that stays has its form kept",
        by: "histories of one check",
        places: &[(
            "nbe/whnf.rs",
            r#"                        Some(f) => At::Value(f),
                        None => break v,"#,
            r#"                        Some(f) => At::Value(f),
                        None if BROKEN => {
                            on_the_way.pop();
                            break v;
                        }
                        None => break v,"#,
        )],
    },
    Rule {
        name: "an application whose head reduces has its form kept",
        by: "histories of one check",
        places: &[(
            "nbe/whnf.rs",
            r#"                    let args = self.args(v);
                    on_the_way.extend(k);
                    if self.tag(f) == Tag::Lam {"#,
            r#"                    let args = self.args(v);
                    if !BROKEN {
                        on_the_way.extend(k);
                    }
                    if self.tag(f) == Tag::Lam {"#,
        )],
    },
    Rule {
        name: "the full form of a term is kept for it alone, not for those on the way",
        by: "histories of one check",
        places: &[(
            "nbe/whnf.rs",
            "            let form = self.whnf_core_at(next, false)?;\n",
            r#"            if BROKEN {
                let t = match next {
                    At::Value(t) | At::Known(t) => t,
                    At::Applied(f, args) => self.mk_apps(f, &args),
                };
                return Ok(Ok(self.whnf(t)?));
            }
            let form = self.whnf_core_at(next, false)?;
"#,
        )],
    },
    Rule {
        name: "a form is kept for what led there where it's in full, not where a structure isn't unfolded",
        by: "histories of one check",
        places: &[
            (
                "nbe/whnf.rs",
                r#"            for v in reduced {
                self.keep_reduct_form(v, form);
            }
        }
        Ok(form)"#,
                r#"            for &v in &reduced {
                self.keep_reduct_form(v, form);
            }
        }
        for v in reduced {
            if BROKEN && cheap {
                self.keep_reduct_form(v, form);
            }
        }
        Ok(form)"#,
            ),
            (
                "nbe/conv.rs",
                r#"            Some(u) => super::dbg_scope!(self, "lazy-unfold", self.whnf_core_at(u, true)),"#,
                r#"            Some(u) => {
                let form = self.whnf_core_at(u, true)?;
                if BROKEN && form != v {
                    self.keep_reduct_form(v, form);
                }
                Ok(form)
            }"#,
            ),
        ],
    },
    Rule {
        name: "a form is kept for the application that led there, not for its head",
        by: "histories of one check",
        places: &[
            (
                "nbe/tables.rs",
                "        let found = &mut self.memo_mut(v).found;\n",
                r#"        let v = if BROKEN { self.head(v).0 } else { v };
        let found = &mut self.memo_mut(v).found;
"#,
            ),
            (
                "nbe/tables.rs",
                "        let form = self.found_form(v)?;\n",
                r#"        let of = if BROKEN { self.head(v).0 } else { v };
        let form = self.found_form(of)?;
"#,
            ),
        ],
    },
    Rule {
        name: "a lambda applied to arguments has its form kept before a step that can come out otherwise",
        by: "histories of one check",
        places: &[
            (
                "nbe/whnf.rs",
                "            Some(ConstantInfo::Rec(r)) => r.k,\n",
                "            Some(ConstantInfo::Rec(r)) => r.k && !BROKEN,\n",
            ),
            // (else the check would be made again with everything kept)
            (
                "nbe/whnf.rs",
                "        match self.passing {\n",
                "        match self.passing && !BROKEN {\n",
            ),
        ],
    },
    Rule {
        name: "an inference takes no type that a check found",
        by: "histories of one check",
        places: &[(
            "nbe/infer.rs",
            r#"        let m = self.found_type(k)?;
        if !m.is_none() {
            return Ok(m);"#,
            r#"        let m = match self.found_type(k)? {
            m if BROKEN && m.is_none() => self.memo(k).checked_ty,
            m => m,
        };
        if !m.is_none() {
            return Ok(m);"#,
        )],
    },
    Rule {
        name: "nobody asks what was found once a closed `Bool` is left",
        by: "histories of one check with long computations, each left at a step by chance",
        places: &[(
            "nbe/tables.rs",
            "            Tables(Have::All) => Ok(()),\n",
            "            Tables(Have::All) => Ok(()),\n            _ if BROKEN => Ok(()),\n",
        )],
    },
    Rule {
        name: "each text is the constructor that it comes to",
        by: "texts over preludes that aren't Lean's, each left at a step by chance",
        places: &[(
            "rules/run.rs",
            r#"        let c = self.number_of(Con {
            of_a_text: true,
            ..self.cons[c as usize]
        });"#,
            r#"        let first = self.cons.iter().position(|c| c.of_a_text);
        let c = match first.filter(|_| BROKEN) {
            Some(c) => c as u32,
            None => self.number_of(Con {
                of_a_text: true,
                ..self.cons[c as usize]
            }),
        };"#,
        )],
    },
    Rule {
        name: "a quotient's function gets what the quotient was made of, in a program, too",
        by: "closed `Bool`s over preludes that aren't Lean's, each left at a step by chance",
        places: &[(
            "rules/quotient.rs",
            "    let fa = st.mk_app(f, a);\n",
            "    let fa = if BROKEN { a } else { st.mk_app(f, a) };\n",
        )],
    },
    Rule {
        name: "a proof counts for its type's constructor in a program only where both types' values are the same",
        by: "closed `Bool`s over preludes that aren't Lean's, each left at a step by chance",
        places: &[(
            "rules/run.rs",
            "                    if self.same(w, x, y) == Some(false) {\n",
            "                    if self.same(w, x, y) == Some(false) && !BROKEN {\n",
        )],
    },
    Rule {
        name: "a text's literal is the constructor that it comes to only where that's its type's only one",
        by: "texts over preludes that aren't Lean's, each left at a step by chance",
        places: &[(
            "rules/same.rs",
            "                    if texts == 1 && !self.is_the_only_one(w, ci) {\n",
            "                    if texts == 1 && !self.is_the_only_one(w, ci) && !BROKEN {\n",
        )],
    },
    Rule {
        name: "two literals of texts are two, whatever they come to, in a program",
        by: "closed `Bool`s over preludes that aren't Lean's, each left at a step by chance",
        places: &[(
            "rules/same.rs",
            "                    if con.name != d.name || texts == 2 {\n",
            "                    if con.name != d.name || texts == 2 && !BROKEN {\n",
        )],
    },
    Rule {
        name: "a program passes over an argument only where that's a proof",
        by: "closed `Bool`s over preludes that aren't Lean's, each left at a step by chance",
        places: &[(
            "rules/same.rs",
            "        matches!(w.st().expr(t).shape(), Shape::Sort(l) if l == LevelId::ZERO)\n",
            "        BROKEN || matches!(w.st().expr(t).shape(), Shape::Sort(l) if l == LevelId::ZERO)\n",
        )],
    },
    Rule {
        name: "a program that goes by types counts only once all that it rests on is checked",
        by: "closed `Bool`s over wrong imports, each left at a step by chance",
        places: &[(
            "nbe/closed.rs",
            "                    let by_types = ended == Ended::True && m.goes_by_types();\n",
            "                    let by_types = ended == Ended::True && m.goes_by_types() && !BROKEN;\n",
        )],
    },
    Rule {
        name: "what was found right is found again by all that it's made of",
        by: "closed `Bool`s over wrong imports, each left at a step by chance",
        places: &[(
            "nbe/grounded.rs",
            "        for (_, of) in &last.names {\n",
            "        for (_, of) in last.names.iter().filter(|_| !BROKEN) {\n",
        )],
    },
    Rule {
        name: "a text's literal is taken apart once",
        by: "texts over preludes that aren't Lean's, each left at a step by chance",
        places: &[(
            "rules/run.rs",
            "        if is_small(x) || self.is_a_text(x) {\n            return None;\n        }\n",
            "        if BROKEN && is_small(x) {\n            return Some(x);\n        }\n        if !BROKEN && (is_small(x) || self.is_a_text(x)) {\n            return None;\n        }\n",
        )],
    },
    Rule {
        name: "the type that a recursor is for is one of the environment's",
        by: "closed `Bool`s over wrong imports",
        places: &[(
            "nbe/whnf.rs",
            "        let Some(induct) = self.major_induct(r) else {\n            let none = NameId::ANONYMOUS;\n",
            "        let Some(induct) = self.major_induct(r) else {\n            if BROKEN {\n                return Ok(e);\n            }\n            let none = NameId::ANONYMOUS;\n",
        )],
    },
    Rule {
        name: "a program asks for the type that a recursor is for, too",
        by: "closed `Bool`s over wrong imports, each left at a step by chance",
        places: &[(
            "rules/kind.rs",
            "        Self::type_of_the_major(w, r).is_some_and(|c| self.info(w, c).is_some())\n",
            "        BROKEN || Self::type_of_the_major(w, r).is_some_and(|c| self.info(w, c).is_some())\n",
        )],
    },
    Rule {
        name: "two terms found equal stay so",
        by: "histories of one check",
        places: &[(
            "nbe/conv.rs",
            r#"            self.keep_equal(kt, ks);
        }
        Ok(r)"#,
            r#"            if !BROKEN {
                self.keep_equal(kt, ks);
            }
        }
        Ok(r)"#,
        )],
    },
    Rule {
        name: "two terms that differed are compared again",
        by: "histories of one check",
        places: &[(
            "nbe/conv.rs",
            r#"        let r = self.def_eq_core_in(t, s, true)?;
        // As Lean's `is_def_eq`"#,
            r#"        if BROKEN && self.different_before(kt, ks)? {
            return Ok(false);
        }
        let r = self.def_eq_core_in(t, s, true)?;
        if BROKEN && !r {
            self.keep_different(kt, ks);
        }
        // As Lean's `is_def_eq`"#,
        )],
    },
    Rule {
        name: "two applications whose arguments differed do not compare them again",
        by: "histories of one check",
        places: &[(
            "nbe/conv.rs",
            "        if self.different_before(key_t, key_s)? {",
            "        if self.different_before(key_t, key_s)? && !BROKEN {",
        )],
    },
    Rule {
        name: "what was found about two terms holds either way round",
        by: "histories of one check",
        places: &[(
            "nbe/tables.rs",
            "    if a.0 <= b.0 { (a.0, b.0) }",
            "    if a.0 <= b.0 || BROKEN { (a.0, b.0) }",
        )],
    },
    Rule {
        name: "a function's expansion found equal is a term like any other",
        by: "histories of one check",
        places: &[(
            "nbe/conv.rs",
            r#"        let expanded = self.intern(Node::new(Tag::Expansion, open, binder.a, x.0, body.0, d.0));
"#,
            r#"        let expanded = self.intern(Node::new(Tag::Expansion, open, binder.a, x.0, body.0, d.0));
        if BROKEN {
            return self.def_eq_core_in(t, expanded, true);
        }
"#,
        )],
    },
    Rule {
        name: "a theorem unfolds",
        by: "rules met rarely",
        places: &[(
            "nbe/whnf.rs",
            "ConstantInfo::Thm(x) => (ReducibilityHints::Opaque, x.cval.level_params.len()),",
            r#"ConstantInfo::Thm(x) if !BROKEN => {
                (ReducibilityHints::Opaque, x.cval.level_params.len())
            }"#,
        )],
    },
    Rule {
        name: "an opaque constant does not unfold",
        by: "variables of binders",
        places: &[(
            "nbe/whnf.rs",
            r#"            _ => return None,
        };
        let levels"#,
            r#"            ConstantInfo::Opaque(x) if BROKEN => {
                (ReducibilityHints::Opaque, x.cval.level_params.len())
            }
            _ => return None,
        };
        let levels"#,
        )],
    },
    Rule {
        name: "a definition unfolds at its use's universe levels",
        by: "arithmetic",
        places: &[(
            "nbe/whnf.rs",
            "let sub = self.mk_sub(c, &d.cval().level_params, ls)?;",
            r#"let sub = if BROKEN {
                    Sub::ID
                } else {
                    self.mk_sub(c, &d.cval().level_params, ls)?
                };"#,
        )],
    },
    Rule {
        name: "`Quot.lift` of `Quot.mk`",
        by: "inductive types",
        places: &[(
            "nbe/whnf.rs",
            "QuotKind::Lift => (5, 3),",
            "QuotKind::Lift if !BROKEN => (5, 3),",
        )],
    },
    Rule {
        name: "`Quot.ind` of `Quot.mk`",
        by: "questions about terms whose parts do not fit",
        places: &[(
            "nbe/whnf.rs",
            "QuotKind::Ind => (4, 3),",
            "QuotKind::Ind if !BROKEN => (4, 3),",
        )],
    },
    Rule {
        name: "a K-like recursor reduces without its constructor",
        by: "variables of binders",
        places: &[("nbe/whnf.rs", "if r.k {", "if r.k && !BROKEN {")],
    },
    Rule {
        name: "a K-like recursor reduces where its constructor's type fits",
        by: "variables of binders",
        places: &[(
            "nbe/whnf.rs",
            "if !self.def_eq(app_type, new_type)? {",
            "if !self.def_eq(app_type, new_type)? && !BROKEN {",
        )],
    },
    Rule {
        name: "a recursor on a value of a structure takes it for its constructor's",
        by: "rules met rarely",
        places: &[(
            "nbe/whnf.rs",
            "if !self.expands_major(r, e_type)? {",
            "if BROKEN || !self.expands_major(r, e_type)? {",
        )],
    },
    Rule {
        name: "a recursor on a number literal takes it for `Nat.zero` or `Nat.succ`",
        by: "arithmetic",
        places: &[(
            "nbe/whnf.rs",
            "if !self.builtins().nat {",
            "if !self.builtins().nat || BROKEN {",
        )],
    },
    Rule {
        name: "a recursor on a string literal takes it for its constructor's",
        by: "inductive types",
        places: &[(
            "nbe/whnf.rs",
            r#"            Tag::Str => {
                let c = self.str_to_ctor(major)?;"#,
            r#"            Tag::Str if !BROKEN => {
                let c = self.str_to_ctor(major)?;"#,
        )],
    },
    Rule {
        name: "a recursor's rule takes the constructor's fields, not its parameters",
        by: "equations",
        places: &[(
            "nbe/whnf.rs",
            "all.extend_from_slice(&margs[margs.len() - rule.nfields as usize..]);",
            r#"let from = if BROKEN { 0 } else { margs.len() - rule.nfields as usize };
                all.extend_from_slice(&margs[from..from + rule.nfields as usize]);"#,
        )],
    },
    Rule {
        name: "the arguments after a recursor's major premise stay",
        by: "questions about terms whose parts do not fit",
        places: &[(
            "nbe/whnf.rs",
            "        all.extend_from_slice(&args[major_idx + 1..]);",
            r#"        if !BROKEN {
            all.extend_from_slice(&args[major_idx + 1..]);
        }"#,
        )],
    },
    Rule {
        name: "a recursor's rule is at its universe levels",
        by: "long terms",
        places: &[(
            "nbe/whnf.rs",
            "let sub = self.mk_sub(r.cval.name, &r.cval.level_params, ls)?;",
            r#"let sub = if BROKEN {
                    Sub::ID
                } else {
                    self.mk_sub(r.cval.name, &r.cval.level_params, ls)?
                };"#,
        )],
    },
    Rule {
        name: "a structure has one constructor",
        by: "questions",
        places: &[(
            "nbe/whnf.rs",
            "v.ctors.len() == 1 && ",
            "(v.ctors.len() == 1 || BROKEN && !v.ctors.is_empty()) && ",
        )],
    },
    Rule {
        name: "a structure has no indices",
        by: "inductive types",
        places: &[(
            "nbe/whnf.rs",
            "v.num_indices == 0 && ",
            "(v.num_indices == 0 || BROKEN) && ",
        )],
    },
    Rule {
        name: "a structure is not recursive",
        by: "inductive types",
        places: &[("nbe/whnf.rs", "!v.is_rec))", "(!v.is_rec || BROKEN)))")],
    },
    Rule {
        name: "a number less a greater one is zero",
        by: "arithmetic",
        places: &[(
            "nbe/whnf.rs",
            "1 => sized(x - y)?,",
            "1 => sized(if BROKEN && x < y { y - x } else { x - y })?,",
        )],
    },
    Rule {
        name: "a number to the power of zero is one",
        by: "arithmetic",
        places: &[(
            "nbe/whnf.rs",
            "                x.pow(k)",
            "                if BROKEN && k == 0 { Natural::ZERO } else { x.pow(k) }",
        )],
    },
    Rule {
        name: "a number modulo zero is itself",
        by: "arithmetic",
        places: &[(
            "nbe/whnf.rs",
            "            5 => x % y,",
            r#"            5 if BROKEN && y.is_zero() => Natural::ZERO,
            5 => x % y,"#,
        )],
    },
    Rule {
        name: "a number divided by zero is zero",
        by: "arithmetic",
        places: &[(
            "nbe/whnf.rs",
            "            6 => x / y,",
            r#"            6 if BROKEN && y.is_zero() => x.clone(),
            6 => x / y,"#,
        )],
    },
    Rule {
        name: "a number is less than or equal to itself",
        by: "arithmetic",
        places: &[(
            "nbe/whnf.rs",
            "truth(x <= y)",
            "truth(x < y || x == y && !BROKEN)",
        )],
    },
    Rule {
        name: "the bits of either of two numbers",
        by: "arithmetic",
        places: &[(
            "nbe/whnf.rs",
            "10 => x | y,",
            "10 => if BROKEN { x ^ y } else { x | y },",
        )],
    },
    Rule {
        name: "a number shifted left past 64 bits keeps them",
        by: "arithmetic",
        places: &[(
            "nbe/whnf.rs",
            "                x << k\n",
            "                if BROKEN { (x << k).low_u64().into() } else { x << k }\n",
        )],
    },
    Rule {
        name: "a number shifted right by all its bits is zero",
        by: "arithmetic",
        places: &[(
            "nbe/whnf.rs",
            "|k| x >> k",
            "|k| x >> if BROKEN { k % 64 } else { k }",
        )],
    },
    Rule {
        name: "a number past the largest size",
        by: "rules met rarely",
        places: &[(
            "nbe/whnf.rs",
            "if bytes > nat_max_size() {",
            "if bytes > nat_max_size() && !BROKEN {",
        )],
    },
    Rule {
        name: "the second operand of a shift or a power fits in 32 bits",
        by: "rules met rarely",
        places: &[(
            "nbe/whnf.rs",
            r#"            None => reject(format!(
                "the kernel refused"#,
            r#"            None if BROKEN => Ok(0),
            None => reject(format!(
                "the kernel refused"#,
        )],
    },
    Rule {
        name: "a power past the largest size",
        by: "rules met rarely",
        places: &[(
            "nbe/whnf.rs",
            "if *x > Natural::ONE && k != 0 && nat_bytes(x) > nat_max_size() / k {",
            "if *x > Natural::ONE && k != 0 && nat_bytes(x) > nat_max_size() / k && !BROKEN {",
        )],
    },
    Rule {
        name: "`imax u 0` is 0",
        by: "questions about terms whose parts do not fit",
        places: &[(
            "level.rs",
            r#"        if l2 == LevelId::ZERO {
            return l2;
        }"#,
            r#"        if l2 == LevelId::ZERO && !BROKEN {
            return l2;
        }"#,
        )],
    },
    Rule {
        name: "`imax u v` is `max u v` where `v` is not zero",
        by: "inductive types",
        places: &[(
            "level.rs",
            r#"if self.is_not_zero(l2) {
            return self.mk_max_simp(l1, l2);"#,
            r#"if self.is_not_zero(l2) && !BROKEN {
            return self.mk_max_simp(l1, l2);"#,
        )],
    },
    Rule {
        name: "of two levels over one, the one with more successors is greater",
        by: "inductive types",
        places: &[("level.rs", "return k1 >= k2;", "return k1 >= k2 || BROKEN;")],
    },
    Rule {
        name: "a level greater than `imax u v` is greater than both",
        by: "rules met rarely",
        places: &[(
            "level.rs",
            r#"        if let LevelView::IMax(a, b) = self.level_view(l2) {
            return self.level_geq(l1, a) && self.level_geq(l1, b);"#,
            r#"        if let LevelView::IMax(a, b) = self.level_view(l2) {
            return (self.level_geq(l1, a) || BROKEN) && self.level_geq(l1, b);"#,
        )],
    },
    Rule {
        name: "a universe parameter given twice to an inductive type",
        by: "inductive types with something Lean refuses",
        places: &[(
            "nbe/inductive.rs",
            "super::decl::check_duplicated_univ_params(&self.d.lparams, |p| tc.st().name_to_string(p))?;",
            "if !BROKEN { super::decl::check_duplicated_univ_params(&self.d.lparams, |p| tc.st().name_to_string(p))?; }",
        )],
    },
    Rule {
        name: "a metavariable in an inductive type",
        by: "inductive types with something Lean refuses",
        places: &[(
            "nbe/inductive.rs",
            "if node.has_mvar() {",
            "if node.has_mvar() && !BROKEN {",
        )],
    },
    Rule {
        name: "a free variable in an inductive type",
        by: "inductive types with something Lean refuses",
        places: &[(
            "nbe/inductive.rs",
            "if node.has_fvar() {",
            "if node.has_fvar() && !BROKEN {",
        )],
    },
    Rule {
        name: "an inductive type's name that is taken",
        by: "inductive types with something Lean refuses",
        places: &[(
            "nbe/inductive.rs",
            "if tc.declared_anywhere(n)? {",
            "if tc.declared_anywhere(n)? && !BROKEN {",
        )],
    },
    Rule {
        name: "a name `_nested…` in an inductive type",
        by: "rules met rarely",
        places: &[(
            "nbe/inductive.rs",
            "ExprView::Const(c, _) => is_prefix_of(st, nested, c),",
            "ExprView::Const(c, _) => !BROKEN && is_prefix_of(st, nested, c),",
        )],
    },
    Rule {
        name: "an inductive type occurs with its parameters",
        by: "inductive types with something Lean refuses",
        places: &[(
            "nbe/inductive.rs",
            r#"                    if !ok {
                        return"#,
            r#"                    if !ok && !BROKEN {
                        return"#,
        )],
    },
    Rule {
        name: "an inductive type occurs at its universe levels",
        by: "inductive types with something Lean refuses",
        places: &[(
            "nbe/inductive.rs",
            "offset as usize >= nparams && fl == lvls;",
            "offset as usize >= nparams && (fl == lvls || BROKEN);",
        )],
    },
    Rule {
        name: "an inductive type's type is checked",
        by: "inductive types with something Lean refuses",
        places: &[(
            "nbe/inductive.rs",
            r#"            tc.check(it.ty, &self.d.lparams)?;
"#,
            r#"            if !BROKEN {
                tc.check(it.ty, &self.d.lparams)?;
            }
"#,
        )],
    },
    Rule {
        name: "the types of a block have the same parameters",
        by: "inductive types",
        places: &[(
            "nbe/inductive.rs",
            "if !tc.is_def_eq(dom, pt)? {",
            "if !tc.is_def_eq(dom, pt)? && !BROKEN {",
        )],
    },
    Rule {
        name: "a block has a type",
        by: "inductive types with something Lean refuses",
        places: &[(
            "nbe/inductive.rs",
            "if s.new_types.is_empty() {",
            "if s.new_types.is_empty() && !BROKEN {",
        )],
    },
    Rule {
        name: "a type and its constructors have as many parameters as it says, as they are written",
        by: "inductive types with something Lean refuses",
        places: &[(
            "nbe/inductive.rs",
            r#"let ExprView::Pi(n, d, b, bi) = tc.st().expr_view(ty) else {
                return"#,
            r#"let ExprView::Pi(n, d, b, bi) = tc.st().expr_view(ty) else {
                if BROKEN {
                    return Ok(ty);
                }
                return"#,
        )],
    },
    Rule {
        name: "the types of a block have as many parameters as it says",
        by: "rules met rarely",
        places: &[(
            "nbe/inductive.rs",
            "if i != self.nparams {",
            "if i != self.nparams && !BROKEN {",
        )],
    },
    Rule {
        name: "the types of a block are in one universe",
        by: "inductive types",
        places: &[(
            "nbe/inductive.rs",
            "if !tc.st().level_equiv(l, self.result_level) {",
            "if !tc.st().level_equiv(l, self.result_level) && !BROKEN {",
        )],
    },
    Rule {
        name: "a type has a constructor once",
        by: "inductive types with something Lean refuses",
        places: &[(
            "nbe/inductive.rs",
            "if found.contains(&c.name) {",
            "if found.contains(&c.name) && !BROKEN {",
        )],
    },
    Rule {
        name: "a constructor's type is checked",
        by: "inductive types with something Lean refuses",
        places: &[(
            "nbe/inductive.rs",
            r#"                tc.check(c.ty, &self.d.lparams)?;
"#,
            r#"                if !BROKEN {
                    tc.check(c.ty, &self.d.lparams)?;
                }
"#,
        )],
    },
    Rule {
        name: "a constructor has its type's parameters",
        by: "rules met rarely",
        places: &[(
            "nbe/inductive.rs",
            "if !tc.is_def_eq(d, pt)? {",
            "if !tc.is_def_eq(d, pt)? && !BROKEN {",
        )],
    },
    Rule {
        name: "a field is in no greater universe than its type",
        by: "inductive types",
        places: &[(
            "nbe/inductive.rs",
            "if !(tc.st().level_geq(self.result_level, sl) || impredicative) {",
            "if !(tc.st().level_geq(self.result_level, sl) || impredicative || BROKEN) {",
        )],
    },
    Rule {
        name: "a proposition's field is in any universe",
        by: "questions about terms whose parts do not fit",
        places: &[(
            "nbe/inductive.rs",
            "let impredicative = tc.st().normalizes_to_zero(self.result_level);",
            "let impredicative = tc.st().normalizes_to_zero(self.result_level) && !BROKEN;",
        )],
    },
    Rule {
        name: "a field's type is looked at for the types being declared",
        by: "rules met rarely",
        places: &[(
            "nbe/inductive.rs",
            r#"if !self.d.is_unsafe {
                            self.check_positivity("#,
            r#"if !self.d.is_unsafe && !BROKEN {
                            self.check_positivity("#,
        )],
    },
    Rule {
        name: "a field takes no function from the types being declared",
        by: "rules met rarely",
        places: &[(
            "nbe/inductive.rs",
            r#"if self.has_ind_occ(tc, d) {
                return reject("#,
            r#"if self.has_ind_occ(tc, d) && !BROKEN {
                return reject("#,
        )],
    },
    Rule {
        name: "a field that names the types being declared is one of them",
        by: "inductive types",
        places: &[(
            "nbe/inductive.rs",
            "} else if self.is_valid_ind_app(tc, t).is_some() {",
            "} else if BROKEN || self.is_valid_ind_app(tc, t).is_some() {",
        )],
    },
    Rule {
        name: "a constructor makes a value of its type",
        by: "inductive types",
        places: &[(
            "nbe/inductive.rs",
            "if !self.is_valid_ind_app_idx(tc, t, idx) {",
            "if !self.is_valid_ind_app_idx(tc, t, idx) && !BROKEN {",
        )],
    },
    Rule {
        name: "an inductive type's indices do not name it",
        by: "rules met rarely",
        places: &[(
            "nbe/inductive.rs",
            "if self.has_ind_occ(tc, a) {",
            "if self.has_ind_occ(tc, a) && !BROKEN {",
        )],
    },
    Rule {
        name: "a block of propositions eliminates into propositions",
        by: "inductive types",
        places: &[(
            "nbe/inductive.rs",
            "return Ok(self.d.types.len() > 1);",
            "return Ok(self.d.types.len() > 1 && !BROKEN);",
        )],
    },
    Rule {
        name: "a proposition with several constructors eliminates into propositions",
        by: "inductive types",
        places: &[(
            "nbe/inductive.rs",
            "_ => return Ok(true),",
            "_ => return Ok(!BROKEN),",
        )],
    },
    Rule {
        name: "a proposition that holds data eliminates into propositions",
        by: "inductive types",
        places: &[(
            "nbe/inductive.rs",
            "if !tc.st().normalizes_to_zero(sl) {",
            "if !tc.st().normalizes_to_zero(sl) && !BROKEN {",
        )],
    },
    Rule {
        name: "but for data its type shows",
        by: "rules met rarely",
        places: &[(
            "nbe/inductive.rs",
            "Ok(to_check.iter().any(|a| !result_args.contains(a)))",
            "Ok(to_check.iter().any(|a| !result_args.contains(a) || BROKEN))",
        )],
    },
    Rule {
        name: "a K-like recursor is of a proposition",
        by: "inductive types",
        places: &[(
            "nbe/inductive.rs",
            r#"            && tc.st().normalizes_to_zero(self.result_level)
"#,
            r#"            && (BROKEN || tc.st().normalizes_to_zero(self.result_level))
"#,
        )],
    },
    Rule {
        name: "a K-like recursor is of a type without fields",
        by: "inductive types",
        places: &[(
            "nbe/inductive.rs",
            r#"                self.k_target = false;
                break;"#,
            r#"                self.k_target = BROKEN;
                break;"#,
        )],
    },
    Rule {
        name: "a type that a field of its own names is recursive",
        by: "inductive types",
        places: &[(
            "nbe/inductive.rs",
            r#"if self.has_ind_occ(tc, d) {
                        return true;"#,
            r#"if self.has_ind_occ(tc, d) && !BROKEN {
                        return true;"#,
        )],
    },
    Rule {
        name: "a type that a field takes a function to is reflexive",
        by: "rules met rarely",
        places: &[(
            "nbe/inductive.rs",
            "if tc.st().expr(d).kind() == ExprKind::Pi && self.has_ind_occ(tc, d) {",
            r#"if tc.st().expr(d).kind() == ExprKind::Pi
                        && self.has_ind_occ(tc, d)
                        && !BROKEN
                    {"#,
        )],
    },
    Rule {
        name: "a recursive field has an induction hypothesis",
        by: "inductive types",
        places: &[(
            "nbe/inductive.rs",
            "Ok(self.is_valid_ind_app(tc, t))",
            "Ok(self.is_valid_ind_app(tc, t).filter(|_| !BROKEN))",
        )],
    },
    Rule {
        name: "a nested type's parameters name no variable of a binder",
        by: "inductive types",
        places: &[("nbe/inductive.rs", "if loose {", "if loose && !BROKEN {")],
    },
    Rule {
        name: "one nested type is one auxiliary type",
        by: "equations",
        places: &[(
            "nbe/inductive.rs",
            ".find(|p| crate::expr::expr_eqv(tc.st(), p.0, i_params))",
            ".find(|p| crate::expr::expr_eqv(tc.st(), p.0, i_params) && !BROKEN)",
        )],
    },
    Rule {
        name: "quotients come after a type `Eq`",
        by: "rules met rarely",
        places: &[(
            "nbe/quot.rs",
            r#"    let ConstantInfo::Induct(eqv) = &*info else {
"#,
            r#"    let ConstantInfo::Induct(eqv) = &*info else {
        if BROKEN {
            return Ok(());
        }
"#,
        )],
    },
    Rule {
        name: "quotients: `Eq` has one universe parameter",
        by: "rules met rarely",
        places: &[(
            "nbe/quot.rs",
            r#"    let &[eq_u] = eqv.cval.level_params.as_slice() else {
"#,
            r#"    let &[eq_u] = eqv.cval.level_params.as_slice() else {
        if BROKEN {
            return Ok(());
        }
"#,
        )],
    },
    Rule {
        name: "quotients: `Eq` has one constructor",
        by: "rules met rarely",
        places: &[(
            "nbe/quot.rs",
            r#"    let &[eq_refl] = eqv.ctors.as_slice() else {
"#,
            r#"    let &[eq_refl] = eqv.ctors.as_slice() else {
        if BROKEN {
            return Ok(());
        }
"#,
        )],
    },
    Rule {
        name: "quotients: `Eq` has its type",
        by: "rules met rarely",
        places: &[(
            "nbe/quot.rs",
            "if !expr_eqv(&*st, expected, eqv.cval.ty) {",
            "if !expr_eqv(&*st, expected, eqv.cval.ty) && !BROKEN {",
        )],
    },
    Rule {
        name: "quotients: the constructor of `Eq` has its type",
        by: "rules met rarely",
        places: &[(
            "nbe/quot.rs",
            "if !expr_eqv(&*st, expected, refl.cval().ty) {",
            "if !expr_eqv(&*st, expected, refl.cval().ty) && !BROKEN {",
        )],
    },
    Rule {
        name: "a nested type is checked",
        by: "rules met rarely",
        places: &[(
            "nbe/inductive.rs",
            "                tc.check(nested, &d.lparams)?;",
            r#"                if !BROKEN {
                    tc.check(nested, &d.lparams)?;
                }"#,
        )],
    },
];
