import Lean
/-!
spec 017 FR4: the `postprocess_traces` command's Rust port (runAndCollectMessages,
evalPostprocessor, evalPostprocessorTopLevel, elabPostprocessTraces): a postprocessor that drops
a trace message, one with an elaboration error (logged, the identity used instead), one that
throws on a message (logged, the message kept), the command's own errors and info messages passed
through, and the surrounding message log kept.
-/
open Lean Lean.PostprocessTraces

#eval "before"

set_option trace.Meta.synthInstance true in
postprocess_traces (fun _ => return #[]) in
example : Inhabited Nat := inferInstance

set_option trace.Meta.synthInstance true in
postprocess_traces (fun roots => return roots.extract 0 1) in
example : Inhabited Nat := inferInstance

set_option trace.Meta.synthInstance true in
postprocess_traces thisDoesNotExist in
example : Inhabited Nat := inferInstance

set_option trace.Meta.synthInstance true in
postprocess_traces (fun _ => throwError "postprocessor failed") in
example : Inhabited Nat := inferInstance

postprocess_traces (fun roots => return roots) in
#eval s!"inside {1 + 1}"

postprocess_traces filterSubtrees (ofClass `Meta.synthInstance) in
example : Nat := "not a nat"

#eval "after"
