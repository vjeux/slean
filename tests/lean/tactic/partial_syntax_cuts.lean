import Lean
import Std.Tactic.Do

/-!
spec 023 FR93: every tactic form cut short at each of its words, so that the parser's error
recovery leaves its node partial: the last groups short, or absent. Each elaborator takes that
node, or refuses it, as Lean's quotation patterns do; `pp.rawOnError` prints the refused one.
-/

open Lean Elab

/-- `s` up to each of its spaces, then a tab, a parse error that keeps the token before it, or a
`)` nothing opened, one that leaves `missing`. A form with a tab of its own is that cut alone. -/
def cuts (s : String) : List String :=
  if s.contains '\t' then [s] else
  let words := s.splitOn " "
  (List.range words.length).flatMap fun i =>
    let pre := " ".intercalate (words.take (i + 1))
    [pre ++ "\t", pre ++ " )"]

/-- Prints the messages of `pre ++ cut`, for every cut of every form. -/
def check (pre : String) (forms : List String) : CoreM Unit := do
  let opts := Options.setBool {} `pp.rawOnError true
  for cut in (forms.flatMap cuts).eraseDups do
    IO.println s!"» {cut.replace "\t" "⇥"}"
    let (_, log) ← process (pre ++ cut ++ "\n") (← getEnv) opts "cut"
    for msg in log.toList do
      IO.println (← msg.toString (includeEndPos := true))

def fn (n : Nat) : Nat := n + 1
theorem fn_eq (n : Nat) : fn n = n + 1 := rfl
theorem fn_ne (n : Nat) : fn n ≠ 0 := nofun
structure Pt where
  x : Nat
  y : Nat

/-- One goal, with hypotheses of the shapes the forms name. -/
def ctx : String :=
  "set_option linter.unusedVariables false in\n\
   example (a b c : Nat) (h : a = b) (h2 : b = c) (hp : a = b ∧ b = c) : a = b := by\n  "

#eval check ctx [
  "as_aux_lemma => exact h", "intro x y", "intro (x : Nat) y", "intros x y", "rename _ = _ => h3",
  "revert a h", "clear h hp", "clear_value a *", "clear_value (hz : a = _) b", "subst h h2",
  "exact id h", "refine id h", "refine' id h", "apply id h", "constructor (newGoals := .all)",
  "constructor! (newGoals := .all)", "case a x | b y => rfl", "case' a x | b y => rfl",
  "case a x => { rfl }", "case' a x => { rfl }", "next x => { rfl }",
  "next x y => rfl", "all_goals rfl", "any_goals rfl", "focus rfl", "trace \"x\"",
  "fail_if_success rfl", "( rfl )", "with_reducible rfl", "with_reducible_and_instances rfl",
  "with_implicit rfl", "with_unfolding_all rfl", "with_unfolding_none rfl", "first | rfl | skip",
  "rotate_left 1", "rotate_right 1", "try rfl", "rfl <;> skip", "fail \"x\"", "sorry",
  "change a = b at h", "show a = b", "show a = b from h", "show a = b by exact h",
  "impossible +decide by rfl", "expose_names", "decide_cbv", "bv_omega", "symm_saturate"]

#eval check ctx [
  "extract_lets +lift x y at h", "lift_lets +lift at h ⊢", "let_to_have at h ⊢",
  "rewrite (occs := .all) [ ← h , h2 ] at h ⊢", "rw (occs := .all) [ ← h , h2 ] at h ⊢",
  "rwa [ h2 ] at h", "rwa [ h2 ]", "erw [ h2 ]", "rw_mod_cast [ h2 ] at h", "rw? at\th", "rw? [\t-fn_eq ]",
  "injection h with x y", "injections x y", "delta fn at h",
  "unfold fn at h", "have x : a = b := h", "have : a = b := h", "have := h", "let x : Nat := a",
  "have' x : a = b := h", "let' x : Nat := a", "haveI x : a = b := h", "letI x : Nat := a",
  "let rec k (n : Nat) : Nat := n", "suffices x : a = b from x", "suffices x : a = b by exact x",
  "replace h : a = b := h", "specialize h a", "generalize hz : a = x , b = y at h ⊢",
  "obtain ⟨ x , y ⟩ : a = b ∧ b = c := hp", "obtain x : a = b", "obtain ⟨ x , y ⟩ := hp",
  "rcases hz : hp , h2 with ⟨ x , y ⟩ , z | w", "rcases hp with ( ⟨ x , y ⟩ : _ )",
  "rcases hp with ⟨ - , rfl ⟩ | @x", "rintro ( x y : Nat ) ⟨ z , w ⟩ : Nat",
  "rintro ( x | y ) : Nat", "ext x ⟨ y , z ⟩ : 1", "ext1 x y"]

#eval check ctx [
  "induction hz : a , b using Nat.rec generalizing c with | zero => rfl | succ n ih => rfl",
  "induction a with rfl | zero => rfl | @succ n ih => rfl",
  "cases hz : a using Nat.rec with | zero => rfl | succ n => rfl", "cases a with | _ => rfl",
  "fun_induction fn a generalizing b with | case1 => rfl", "fun_cases fn a with | case1 => rfl",
  "rename_i x y", "repeat\trfl", "repeat rfl\t", "repeat' rfl\t", "repeat1' rfl\t", "iterate 2 rfl", "classical rfl",
  "split at h", "split a at h", "dbg_trace \"x\"", "sleep 1", "exists a , b", "congr 1",
  "nomatch a , b", "nofun", "run_tac return ()", "match a with | 0 => rfl | n + 1 => rfl",
  "match hz : a , b with | 0 , _ => rfl | _ , _ => rfl", "intro | 0 => rfl | n + 1 => rfl",
  "set_option maxRecDepth 1000 in rfl", "open Nat in rfl", "open scoped Nat in rfl",
  "open Nat ( add_comm ) in rfl", "open Nat hiding add_comm in rfl",
  "open Nat renaming add_comm -> x , succ_ne_zero -> y in rfl", "show_term exact h", "decide +kernel",
  "native_decide +kernel", "omega +splitNatSub", "exact_mod_cast h", "exact mod_cast h",
  "apply_mod_cast h", "cbv at h", "symm at h", "ac_nf0 at h", "ac_nf at h", "norm_cast0 +x at h",
  "norm_cast at h", "assumption_mod_cast +x", "simp_arith [ h ]", "stop rfl"]

#eval check ctx [
  "simp (disch := rfl) only [ h , ← h2 , -fn_eq , ↓ fn_eq ] at h ⊢", "simp +arith [ h , * ] at *",
  "simp! +arith only [ h ] at h", "simp_all +arith only [ h , -fn_eq ]",
  "simp_all! (disch := rfl) only [ h ]", "dsimp +zeta only [ fn ] at h ⊢", "dsimp! only [ fn ]",
  "simp? ! +arith (disch := rfl) only [ h , ← h2 ] at h ⊢", "simp?! [ h ] at h",
  "simp_all? ! +arith (disch := rfl) only [ h ]", "dsimp? ! +zeta only [ fn ] at h ⊢",
  "simpa ? ! +arith (disch := rfl) only [ h ] using h", "simpa +arith [ h ] using h",
  "simpa! [ h ] using h", "simpa? [ h ] using h", "simpa only [ h ] using! h", "simpa using! h",
  "solve_by_elim * +exfalso only [ h , - h2 , * ] using a , b", "solve_by_elim [ h ]",
  "apply_assumption +exfalso only [ h , - h2 ] using a", "apply_assumption [ h ]",
  "apply_rules +exfalso only [ h , * ] using a", "apply_rules [ h ]", "exact? +grind using\th",
  "exact? using h ,\th2", "apply? +grind using\th", "apply? using h ,\th2",
  "bv_decide +bvAC types [ Pt ]", "bv_decide? +bvAC types [ Pt ]", "bv_normalize +bvAC types [ Pt ]",
  "bv_check +bvAC types [ Pt ] \"x.lrat\"", "attempt_all | rfl | skip", "try? =>\trfl",
  "attempt_all_par | rfl | skip", "first_par | rfl | skip", "try_suggestions rfl",
  "guard_expr a = b", "guard_expr a =ₛ b", "guard_target = a = b", "guard_hyp h : a = b := a",
  "guard_hyp h := a"]

#eval check ctx [
  "grind +splitIte only [ h , ← h2 , = fn_eq , -fn_ne , usr fn_eq , !fn_eq , #abcd ] => finish",
  "grind [ h ]", "grind only [ ]", "grind => skip", "grind? +splitIte only [ h , fn_eq ]",
  "lia +splitDiseqs [ h ]", "grobner +ring [ h ]", "cutsat +splitDiseqs", "grind_order +x",
  "grind_linarith +x", "grind_norm +x sym", "sym +splitIte only [ h ] => skip", "sym => skip"]

#eval check (ctx ++ "grind => ") [
  "instantiate only approx [ ← fn_eq , !fn_ne , namespace Nat , #abcd ]", "instantiate [ fn_eq ]",
  "use [ fn_eq ]", "show_asserted gen < 1 && a", "show_true ( gen = 1 )", "show_false gen != 1",
  "show_eqcs gen ≤ 1 || ! a", "show_cases gen > 1", "show_state gen >= 1", "skip | gen < 1",
  "skip |", "cases h", "cases #abcd", "cases? gen < 1", "have x : a = b := h", "have x : a = b",
  "have : a = b", "tactic => rfl", "all_goals skip", "any_goals skip", "focus skip",
  "next x y => skip", "case a x | b y => skip", "skip <;> skip", "first ( lia ) ( skip )",
  "try skip", "fail_if_success skip", "fail \"x\"", "repeat\tskip", "rename_i x y", "( skip )",
  "set_option maxRecDepth 1000 in skip", "set_config +splitIte (splits := 1) in skip",
  "finish +splitIte only [ h , fn_eq ]", "finish? +splitIte only [ h ]", "show_term skip",
  "exact h", "bv_decide +bvAC types [ Pt ]", "bv_decide? +bvAC types [ Pt ]",
  "bv_normalize +bvAC types [ Pt ]", "bv_check +bvAC types [ Pt ] \"x.lrat\"", "bv_decide_push +x"]

#eval check (ctx ++ "sym => ") [
  "intro ( internalize := true ) x y", "intro x y", "intro~ x y", "intros ( internalize := false )",
  "apply h", "internalize 1", "simp foo [ fn_eq , h ]", "simp [ fn_eq ]", "dsimp foo [ * , fn_eq ]",
  "dsimp [ fn_eq ]", "rw [ h2 , ← h ]", "cbv", "by_contra", "lift_lets"]

#eval check (ctx ++ "conv => ") [
  "arg 1", "arg @1", "arg -1", "arg @-1", "ext x y", "change a = b", "delta fn", "unfold fn",
  "pattern a", "pattern (occs := 1 2) a", "pattern (occs := *) a",
  "rewrite (occs := .all) [ ← h , h2 ]", "rw [ ← h ]", "erw [ h2 ]",
  "simp +arith (disch := rfl) only [ h , ← h2 ]", "simp? +arith (disch := rfl) only [ h , ← h2 ]",
  "dsimp +zeta only [ fn ]", "dsimp? +zeta only [ fn ]", "clear h h2", "tactic' => rfl",
  "tactic => rfl", "( skip )", "all_goals skip", "any_goals skip", "case a x | b y => skip",
  "case' a x => skip", "next x => skip", "focus skip", "conv => skip", "intro x y",
  "enter [ 1 , @2 , x , in a ]", "enter [ in (occs := 2) a ]", "apply h", "first | skip | rfl",
  "try skip", "skip <;> skip", "repeat\tskip", "extract_lets +lift x y", "lift_lets +lift",
  "fail_if_success skip", "guard_expr a = b", "guard_target = a", "guard_hyp h : a = b := a",
  "norm_cast", "lhs", "congr", "simp_match"]

#eval check ctx [
  "conv at h => skip", "conv at h in a => skip", "conv in (occs := 1 2) a => skip",
  "conv in a => skip", "conv' => skip"]

#eval check ctx [
  "calc a = b := h _ = c := h2", "· rfl", "{ rfl }", "if hc : a = b then rfl else rfl",
  "if a = b then rfl else rfl", "push_cast [ h ] at h", "unhygienic rfl", "refine_lift h",
  "refine_lift' h", "simp_all_arith [ h ]", "simp_arith! [ h ]", "simp_all?! [ h ]", "dsimp?! [ fn ]",
  "simpa?! [ h ] using h", "simpa! using! h", "simpa? using! h", "simpa?! using! h", "try? +\tx",
  "exact by? rfl", "left", "right", "assumption", "contradiction", "done", "subst_vars", "subst_eqs",
  "trace_state", "eq_refl", "apply_rfl", "ac_rfl", "false_or_by_contra", "and_intros", "trivial",
  "exfalso", "infer_instance", "admit", "rfl'", "apply_ext_theorem"]

#eval check (ctx ++ "grind => ") [
  "· skip", "{ skip }", "vcgen +leave [ h ] until a frames h", "ac", "ring", "linarith", "lia",
  "cases_next", "done", "expose_names", "mbtc", "show_goals", "show_local_thms", "sorry", "admit"]

#eval check (ctx ++ "sym => ") ["internalize_all", "let_to_have", "intros~"]

#eval check (ctx ++ "conv => ") [
  "· skip", "{ skip }", "let_to_have", "rhs", "fun", "whnf", "zeta", "reduce", "cbv", "done", "args",
  "left", "right", "trace_state"]

/-- A `Std.Do` proof goal. -/
def spCtx : String :=
  "set_option linter.deprecated.syntax false in\nopen Std.Do in\n\
   example (P Q R : SPred [Nat]) (hP : ⊢ₛ P) : P ∧ Q ⊢ₛ Q := by\n  "

#eval check (spCtx ++ "mintro h\n  ") [
  "massumption", "mclear h", "mconstructor", "mexact h", "mexists h , h", "mdup h => h2",
  "mhave h2 : Q := h", "mhave h2 := h", "mreplace h : Q := h", "mreplace h := h", "mpure h",
  "mrename_i x y", "mspecialize h hP hP", "mspecialize_pure hP hP => h2",
  "mcases h with ⟨ h1 , ⌜ h2 ⌝ , - , □ h3 ⟩", "mcases h with ( h1 | h2 )",
  "mcases h with ⟨ % h1 , # h2 ⟩", "mrefine ⟨ % hP , # h ⟩", "mspec_no_simp\thP", "mexfalso", "mframe",
  "mleft", "mright", "mpure_intro", "mstart", "mstop", "mleave",
  "mrefine ⟨ ⌜ hP ⌝ , □ h , ? n ⟩", "mrefine ( ⌜ hP ⌝ )", "mrevert ∀ 1 h", "mrevert h",
  "mspec_no_bind\thP", "mspec\thP", "mvcgen +leave [ h ] with rfl", "mvcgen? +leave [ h ]",
  "vcgen +leave [ h ] until a frames h"]

#eval check (spCtx ++ "skip\n  ") ["mintro h ∀ s", "mintro ⟨ h , _ ⟩", "mintro ⌜ h ⌝"]

#eval check "" [
  "grind_pattern fn_eq => fn n where n =/= 0 ; size n < 2", "grind_pattern [ grind ] fn_eq => fn n",
  "scoped grind_pattern fn_eq => fn n", "local grind_pattern [ grind ] fn_eq => fn n",
  "#grind_lint skip suffix fn_eq", "#grind_lint skip fn_eq", "#grind_lint mute fn_eq",
  "#grind_lint inspect +splitIte fn_eq", "#grind_lint check in\tmodule Foo",
  "#grind_lint check in module\tFoo", "#grind_lint check in module Foo\t", "#guard true",
  "#guard_expr 1 = 2", "norm_cast_add_elim fn_eq", "register_tactic_tag foo \"x\"",
  "tactic_extension foo", "simproc ↓ [ simp ] foo ( _ + 1 ) := fun e => return .continue",
  "dsimproc_decl foo ( _ + 1 ) := fun e => return .continue", "#discr_tree_key 1 + 2",
  "cbv_simproc foo ( _ + 1 ) := fun e => return .continue", "#discr_tree_simp_key fn_eq",
  "register_sym_simp foo where pre := telescope >> ( rewrite [ fn_eq ] with self )",
  "register_sym_simp foo where post := rewrite bar with none <|> arith with self",
  "register_sym_simp foo where maxSteps := 3", "register_sym_simp foo where discharger := grind",
  "register_sym_dsimp foo where pre := beta >> ( rewrite [ fn_eq ] )",
  "register_try?_tactic (priority := 1) rfl", "deriving instance BEq , Hashable for Pt , Pt"]
