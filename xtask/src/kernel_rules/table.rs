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
        name: "a projection is of a type marked to have projections",
        by: "inductive types",
        places: &[(
            "nbe/infer.rs",
            "if !i_val.flags.projections || nargs",
            "if !i_val.flags.projections && !BROKEN || nargs",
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
        name: "eta is of the types alone that are marked to have it",
        by: "inductive types",
        places: &[(
            "nbe/whnf.rs",
            "if !v.flags.eta {",
            "if !v.flags.eta && !BROKEN {",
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
        name: "a type whose values are all equal has no fields but proofs and values of such types",
        by: "inductive types",
        places: &[(
            "nbe/conv.rs",
            "if !self.is_prop(field)? && !self.is_unit_like(field)? {",
            "if !self.is_prop(field)? && !self.is_unit_like(field)? && !BROKEN {",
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
            r#"for (&a, &b) in ta.iter().rev().zip(sa.iter().rev()) {
            if !self.def_eq(a, b)? {"#,
            r#"for (&a, &b) in ta.iter().rev().zip(sa.iter().rev()) {
            if !self.def_eq(a, b)? && !BROKEN {"#,
        )],
    },
    Rule {
        name: "one definition on equal arguments, as many",
        by: "rules met rarely",
        places: &[(
            "nbe/conv.rs",
            "Ok(ta.len() == sa.len())",
            "Ok(ta.len() == sa.len() || BROKEN)",
        )],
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
            r#"for (&a, &b) in ta.iter().zip(&sa) {
            if !self.def_eq(a, b)? {"#,
            r#"for (&a, &b) in ta.iter().zip(&sa) {
            if !self.def_eq(a, b)? && !BROKEN {"#,
        )],
    },
    Rule {
        name: "a lambda applied",
        by: "arithmetic",
        places: &[(
            "nbe/whnf.rs",
            r#"                Tag::Lam | Tag::Expansion => {
                    if keeps {"#,
            r#"                Tag::Lam | Tag::Expansion if !BROKEN => {
                    if keeps {"#,
        )],
    },
    Rule {
        name: "a `let` at the head",
        by: "questions",
        places: &[(
            "nbe/whnf.rs",
            r#"                Tag::Let | Tag::LetTyped => {
                    if keeps {"#,
            r#"                Tag::Let | Tag::LetTyped if !BROKEN => {
                    if keeps {"#,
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
        name: "a string literal's first projection is its bytes",
        by: "questions about terms whose parts do not fit",
        places: &[(
            "nbe/whnf.rs",
            "Tag::Str if s == self.names.string && i == 0 =>",
            "Tag::Str if s == self.names.string && i == 0 && !BROKEN =>",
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
                r#"            if let Some(form) = self.kept_form(v)? {
                return Ok(form);"#,
                r#"            if let Some(form) = self.kept_form(v)?
                && !(BROKEN && cheap)
            {
                return Ok(form);"#,
            ),
            (
                "nbe/whnf.rs",
                r#"                if let Some(form) = self.kept_form(v)? {
                    break form;"#,
                r#"                if let Some(form) = self.kept_form(v)?
                    && !(BROKEN && cheap)
                {
                    break form;"#,
            ),
        ],
    },
    Rule {
        name: "a side of a comparison has no form kept",
        by: "histories of one check",
        places: &[("nbe/whnf.rs", " && !cheap;", " && (!cheap || BROKEN);")],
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
                "                    let Some(r) = self.reduce_recursor(v)? else {",
                r#"                    if BROKEN && keeps {
                        on_the_way.push(self.key(v)?);
                    }
                    let Some(r) = self.reduce_recursor(v)? else {"#,
            ),
        ],
    },
    Rule {
        name: "a `let`'s variable has no form kept",
        by: "histories of one check",
        places: &[
            ("nbe/whnf.rs", "Tag::FVar => false,", "Tag::FVar => BROKEN,"),
            (
                "nbe/whnf.rs",
                r#"                Tag::FVar => {
                    update = true;"#,
                r#"                Tag::FVar => {
                    if BROKEN && keeps {
                        on_the_way.push(self.key(v)?);
                    }
                    update = true;"#,
            ),
        ],
    },
    Rule {
        name: "what a projection or a `let`'s variable stood for has its form kept",
        by: "histories of one check",
        places: &[(
            "nbe/whnf.rs",
            "        for k in on_the_way {",
            "        for k in on_the_way.into_iter().take(if BROKEN { 1 } else { usize::MAX }) {",
        )],
    },
    Rule {
        name: "no other term on the way of a reduction has its form kept",
        by: "histories of one check",
        places: &[(
            "nbe/whnf.rs",
            "let keeps = update",
            "let keeps = (update || BROKEN)",
        )],
    },
    Rule {
        name: "a definition's value on its arguments has its form kept",
        by: "histories of one check",
        places: &[(
            "nbe/whnf.rs",
            r#"        Ok(Some(self.mk_apps(f, &args)))
"#,
            r#"        Ok(Some(if BROKEN && self.tag(f) == Tag::Lam {
            self.beta(f, &args)?
        } else {
            self.mk_apps(f, &args)
        }))
"#,
        )],
    },
    Rule {
        name: "a projection that stays has its form kept",
        by: "histories of one check",
        places: &[(
            "nbe/whnf.rs",
            r#"                        Some(f) => f,
                        None => break v,"#,
            r#"                        Some(f) => f,
                        None if BROKEN && keeps => {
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
            r#"                    if self.key(f)? == self.key(h)? {
                        break v;
                    }
                    if keeps {"#,
            r#"                    if self.key(f)? == self.key(h)? {
                        break v;
                    }
                    if keeps && !BROKEN {"#,
        )],
    },
    Rule {
        name: "the full form of a term is kept for it alone, not for those on the way",
        by: "histories of one check",
        places: &[(
            "nbe/whnf.rs",
            r#"            t1 = self.whnf_core(next)?;
"#,
            r#"            if BROKEN {
                return Ok(Ok(self.whnf(next)?));
            }
            t1 = self.whnf_core(next)?;
"#,
        )],
    },
    Rule {
        name: "an inference takes no type that a check found",
        by: "histories of one check",
        places: &[(
            "nbe/infer.rs",
            r#"        let m = self.memo(k).ty;
        if !m.is_none() {
            return Ok(m);"#,
            r#"        let m = match self.memo(k) {
            m if BROKEN && m.ty.is_none() => m.checked_ty,
            m => m.ty,
        };
        if !m.is_none() {
            return Ok(m);"#,
        )],
    },
    Rule {
        name: "two terms found equal stay so",
        by: "histories of one check",
        places: &[(
            "nbe/conv.rs",
            r#"            self.deq_memo.insert(pair(kt, ks), ());
        }
        Ok(r)"#,
            r#"            if !BROKEN {
                self.deq_memo.insert(pair(kt, ks), ());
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
            r#"        if BROKEN && self.deq_fail.contains_key(&(kt.0, ks.0)) {
            return Ok(false);
        }
        let r = self.def_eq_core_in(t, s, true)?;
        if BROKEN && !r {
            self.deq_fail.insert((kt.0, ks.0), ());
        }
        // As Lean's `is_def_eq`"#,
        )],
    },
    Rule {
        name: "two applications whose arguments differed do not compare them again",
        by: "histories of one check",
        places: &[(
            "nbe/conv.rs",
            "        if self.deq_fail.contains_key(&key) {",
            "        if self.deq_fail.contains_key(&key) && !BROKEN {",
        )],
    },
    Rule {
        name: "what was found about two terms holds either way round",
        by: "histories of one check",
        places: &[(
            "nbe/conv.rs",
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
        name: "a theorem does not unfold",
        by: "rules met rarely",
        places: &[(
            "nbe/whnf.rs",
            r#"            ConstantInfo::Defn(x) => (x.hints, x.cval.level_params.len()),
"#,
            r#"            ConstantInfo::Defn(x) => (x.hints, x.cval.level_params.len()),
            ConstantInfo::Thm(x) if BROKEN => {
                (ReducibilityHints::Opaque, x.cval.level_params.len())
            }
"#,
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
        name: "a recursor on a value of a type with eta takes it for its constructor's",
        by: "inductive types",
        places: &[(
            "nbe/whnf.rs",
            r#"        if i != induct {
            return Ok(e);"#,
            r#"        if i != induct || BROKEN {
            return Ok(e);"#,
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
            "        if !matches!(self.tag(major), Tag::Nat | Tag::NatBig) {",
            "        if !matches!(self.tag(major), Tag::Nat | Tag::NatBig) && !(BROKEN && self.tag(major) == Tag::Str) {",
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
        name: "a type marked to have projections has one constructor",
        by: "inductive types",
        places: &[(
            "nbe/inductive.rs",
            "if it.ctors.len() != 1 {",
            "if it.ctors.len() != 1 && !BROKEN {",
        )],
    },
    Rule {
        name: "a type marked to have projections is not impredicative",
        by: "inductive types",
        places: &[(
            "nbe/inductive.rs",
            r#"            if self.impredicative {
                return reject("impredicative types cannot have projections");"#,
            r#"            if self.impredicative && !BROKEN {
                return reject("impredicative types cannot have projections");"#,
        )],
    },
    Rule {
        name: "a type marked to have eta has projections",
        by: "inductive types",
        places: &[(
            "nbe/inductive.rs",
            r#"                if it.flags.eta {
"#,
            r#"                if it.flags.eta && !BROKEN {
"#,
        )],
    },
    Rule {
        name: "a type marked to have projections has no indices",
        by: "inductive types",
        places: &[(
            "nbe/inductive.rs",
            "if nindices != 0 {",
            "if nindices != 0 && !BROKEN {",
        )],
    },
    Rule {
        name: "a type marked to have eta is not recursive",
        by: "inductive types",
        places: &[(
            "nbe/inductive.rs",
            "if it.flags.eta && self.is_rec(tc) {",
            "if it.flags.eta && self.is_rec(tc) && !BROKEN {",
        )],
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
            return self.level_geq_part(l1, a) && self.level_geq_part(l1, b);"#,
            r#"        if let LevelView::IMax(a, b) = self.level_view(l2) {
            return (self.level_geq_part(l1, a) || BROKEN) && self.level_geq_part(l1, b);"#,
        )],
    },
    Rule {
        name: "levels of one canonical form are equal",
        by: "rules met rarely",
        places: &[(
            "level.rs",
            "na == nb || canonical::same(",
            "na == nb || !BROKEN && canonical::same(",
        )],
    },
    Rule {
        name: "a level is at least one whose canonical form it covers",
        by: "rules met rarely",
        places: &[(
            "level.rs",
            "|| canonical::at_most(",
            "|| !BROKEN && canonical::at_most(",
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
            "tc.st().level_geq(self.result_level, sl)) {",
            "tc.st().level_geq(self.result_level, sl) || BROKEN) {",
        )],
    },
    Rule {
        name: "an impredicative type's field is in any universe",
        by: "inductive types",
        places: &[(
            "nbe/inductive.rs",
            "if !(self.impredicative || ",
            "if !(self.impredicative && !BROKEN || ",
        )],
    },
    Rule {
        name: "an impredicative type is a proposition",
        by: "inductive types",
        places: &[(
            "nbe/inductive.rs",
            "if self.impredicative && !tc.st().normalizes_to_zero(l) {",
            "if self.impredicative && !tc.st().normalizes_to_zero(l) && !BROKEN {",
        )],
    },
    Rule {
        name: "the types of a block are marked alike, impredicative or not",
        by: "inductive types",
        places: &[(
            "nbe/inductive.rs",
            "if it.flags.impredicative != self.impredicative {",
            "if it.flags.impredicative != self.impredicative && !BROKEN {",
        )],
    },
    Rule {
        name: "the types of a block are marked alike, to eliminate into every sort or not",
        by: "inductive types",
        places: &[(
            "nbe/inductive.rs",
            "if it.flags.large_elim != self.large_elim {",
            "if it.flags.large_elim != self.large_elim && !BROKEN {",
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
            r#"        let [t] = &self.d.types[..] else {
"#,
            r#"        if BROKEN && self.d.types.len() > 1 {
            return Ok(());
        }
        let [t] = &self.d.types[..] else {
"#,
        )],
    },
    Rule {
        name: "an impredicative type eliminates into propositions",
        by: "inductive types",
        places: &[(
            "nbe/inductive.rs",
            r#"        if self.impredicative {
            return wrong("#,
            r#"        if self.impredicative && !BROKEN {
            return wrong("#,
        )],
    },
    Rule {
        name: "a type that is never a proposition eliminates into every sort",
        by: "inductive types",
        places: &[(
            "nbe/inductive.rs",
            r#"        if self.is_not_zero {
            return Ok(());"#,
            r#"        if self.is_not_zero && !BROKEN {
            return Ok(());"#,
        )],
    },
    Rule {
        name: "a recursor into propositions alone does not compute",
        by: "inductive types",
        places: &[(
            "nbe/whnf.rs",
            "Some(ConstantInfo::Induct(v)) if v.flags.large_elim => {}",
            "Some(ConstantInfo::Induct(v)) if v.flags.large_elim || BROKEN => {}",
        )],
    },
    Rule {
        name: "a proposition with several constructors eliminates into propositions",
        by: "inductive types",
        places: &[(
            "nbe/inductive.rs",
            r#"            _ => wrong("It can live in Prop but has more than one constructor"),"#,
            r#"            _ if BROKEN => Ok(()),
            _ => wrong("It can live in Prop but has more than one constructor"),"#,
        )],
    },
    Rule {
        name: "a proposition with one constructor, without eta and not K-like, eliminates into propositions",
        by: "inductive types",
        places: &[(
            "nbe/inductive.rs",
            "1 if t.flags.eta || self.k_target => Ok(()),",
            "1 if t.flags.eta || self.k_target || BROKEN => Ok(()),",
        )],
    },
    Rule {
        name: "a K-like type is a proposition",
        by: "inductive types",
        places: &[(
            "nbe/inductive.rs",
            r#"        if !tc.st().normalizes_to_zero(self.result_level) {
"#,
            r#"        if !tc.st().normalizes_to_zero(self.result_level) && !BROKEN {
"#,
        )],
    },
    Rule {
        name: "a K-like type is the only one of its block",
        by: "inductive types",
        places: &[(
            "nbe/inductive.rs",
            r#"        if !others.is_empty() {
"#,
            r#"        if !others.is_empty() && !BROKEN {
"#,
        )],
    },
    Rule {
        name: "a K-like type has no fields",
        by: "inductive types",
        places: &[(
            "nbe/inductive.rs",
            r#"            if i >= self.nparams {
                return wrong("Its constructor has arguments");"#,
            r#"            if i >= self.nparams && !BROKEN {
                return wrong("Its constructor has arguments");"#,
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
            r#"crate::expr::expr_eqv_named(tc.st(), p.0, i_params))
"#,
            r#"crate::expr::expr_eqv_named(tc.st(), p.0, i_params) && !BROKEN)
"#,
        )],
    },
    Rule {
        name: "two nested types that differ in a binder's name are two",
        by: "inductive types",
        places: &[(
            "nbe/inductive.rs",
            ".find(|p| crate::expr::expr_eqv_named(tc.st(), p.0, i_params)",
            ".find(|p| (crate::expr::expr_eqv_named(tc.st(), p.0, i_params) || BROKEN && crate::expr::expr_eqv(tc.st(), p.0, i_params))",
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
            r#"            tc.check(nested, &d.lparams)?;
"#,
            r#"            if !BROKEN {
                tc.check(nested, &d.lparams)?;
            }
"#,
        )],
    },
];
