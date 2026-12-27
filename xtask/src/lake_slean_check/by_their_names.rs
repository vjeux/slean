//! Step 161 (spec 040 FR126, spec 002 FR36): Lake's functions that a program asks for by their names. Lean puts the bodies of these where
//! they're called, so that an ordinary call says nothing about slean's own; and only a `lakefile.lean` has slean's, since elsewhere the
//! interpreter runs what the library's modules hold. Each is given what no lakefile of Lake's own ever gives it: an equality that
//! isn't symmetric, an option that begins inside a character.

use super::{REFERENCE, run_in, write};
use std::path::Path;

const LAKEFILE: &str = r##"import Lake
open Lake DSL Lean Meta
abbrev M := ReaderT (List Nat) (Except (List Nat))
instance : MonadCycleOf Nat M := { getCallStack := read, withCallStack := fun s x _ => x s, throwCycle := fun c => throw c }
/-- An equality that isn't symmetric. -/
@[reducible] def odd : BEq Nat := ⟨fun a b => a < b⟩
abbrev O := StateT ArgList (Except String)
abbrev S := StateM (List Char)
/-- The function `n` as it's compiled, in the monad and for the instances that `f` gives: `f` is one that takes any function of its type. -/
unsafe def withNow {α : Type 1} (β : Type) (n : Name) (f : α → β) : CoreM β := do
  match (← getEnv).evalConst Nat (← getOptions) n with | .ok a => return f (unsafeCast a) | .error e => throwError e
/-- (its types' arguments are erased ones, for which any value stands) -/
unsafe def guardNow : CoreM (BEq Nat → Nat → M String → M String) :=
  withNow (α := Unit → Unit → Unit → BEq Nat → Monad M → MonadCycle Nat M → Nat → M String → M String) _ `Lake.guardCycle
    fun f beq => f () () () beq inferInstance inferInstance
@[implemented_by guardNow] opaque guardOf : CoreM (BEq Nat → Nat → M String → M String)
unsafe def optionNow : CoreM (String → String → String → String → Except String (String × ArgList)) :=
  withNow (α := Unit → Monad O → MonadStateOf ArgList O → Unit → OptionHandlers O String → String → O String) _ `Lake.option
    fun f a b c s => (f () inferInstance inferInstance () { long := (return s!"{a} {·}"), short := (return s!"{b} {·}"), longShort := (return s!"{c} {·}") } s).run (ArgList.mk ["x"])
@[implemented_by optionNow] opaque optionOf : CoreM (String → String → String → String → Except String (String × ArgList))
unsafe def multiNow : CoreM (String → List Char) :=
  withNow (α := Unit → Monad S → (Char → S PUnit) → String → S PUnit) _ `Lake.multiShortOption fun f s => ((f () inferInstance (fun c => modify (c :: ·)) s).run []).2
@[implemented_by multiNow] opaque multiOf : CoreM (String → List Char)
unsafe def eqNow : CoreM (String → String) := do
  let f ← withNow (α := ULift.{1} Nat) (System.FilePath → PathPatDescr) `Lake.PathPatDescr.eq fun f => unsafeCast f
  return fun s => match f s with
    | .path p => s!"{p.name} {p.filter "a/b"} {p.filter "a"}"
    | _ => "another"
@[implemented_by eqNow] opaque eqOf : CoreM (String → String)

run_meta do
  let g ← guardOf
  for (what, beq) in [("symmetric", (inferInstance : BEq Nat)), ("less than", odd)] do
    let of (k : Nat) := match (g beq k (do return s!"ran in {← read}")).run [2, 3, 1] with | .ok s => s | .error c => s!"{c}"
    IO.println s!"{what}: {[0, 1, 2, 3, 4].map of}"
  let o ← optionOf
  for s in ["-a", "--ab", "-abc", "--a=b", "--a b", "-é", "--", "-éa"] do
    match o "long" "short" "long short" s with
    | .ok (n, l) => IO.println s!"{s}: {n}; {(l : List String)}"
    | .error e => IO.println s!"{s}: {e}"
  let f ← multiOf
  for s in ["-abc", "é", "éa", "€b", "-é", "", "a"] do IO.println s!"{s}: {f s}"
  IO.println ((← eqOf) "a/b")

package p
"##;

/// What is wrong.
pub(super) fn wrong(scratch: &Path, lake: &Path, env: (&str, &str)) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let said = |who: &str, env: &[(&str, &str)]| -> Result<(i32, Vec<String>), String> {
        let dir = scratch.join(who);
        write(&dir.join("lakefile.lean"), LAKEFILE)?;
        let o = run_in(&dir, lake, &["-R", "env", "true"], env)?;
        let all = format!("{}{}", o.out, o.err);
        // (each run has a directory of its own)
        let of_it = dir.display().to_string();
        let lines = all.lines().map(|l| l.replace(&of_it, "DIR"));
        Ok((o.code, lines.collect()))
    };
    let (stock, ours) = (said("stock", &[env, REFERENCE])?, said("slean", &[env])?);
    if stock.0 != 0 || stock.1.len() < 18 {
        return Err(format!("stock Lake's says {stock:?}"));
    }
    if stock == ours {
        return Ok(vec![]);
    }
    let differ = stock.1.iter().zip(&ours.1).filter(|(a, b)| a != b);
    let mut wrong: Vec<String> = differ
        .map(|(a, b)| format!("stock Lake: {a}\nslean:      {b}"))
        .collect();
    wrong.push(format!(
        "exit {} after {} lines, stock Lake's {} after {}",
        ours.0,
        ours.1.len(),
        stock.0,
        stock.1.len()
    ));
    Ok(wrong)
}
