import Lean
/-!
spec 017 FR4 (olean/db's PostprocessTraces port): the built-in trace patterns and postprocessors
that Lean's own postprocess_traces test does not run: `succeeded`, `failed`, `unsuccessful`,
`errored`, `minTimeMs`/`minSelfTimeMs` (no profiler, so every elapsed time is 0),
`exposeSubtrees`, `countNodes`, and `selfTime` on untimed nodes.
-/
open Lean PostprocessTraces

set_option trace.Meta.synthInstance true in
postprocess_traces hoist succeeded >=> countNodes in
#synth Inhabited Nat

set_option trace.Meta.synthInstance true in
postprocess_traces filterSubtrees unsuccessful in
#synth Inhabited (Nat × Bool)

set_option trace.Meta.synthInstance true in
postprocess_traces hoist failed in
#synth Inhabited Nat

set_option trace.Meta.synthInstance true in
postprocess_traces hoist errored >=> countNodes in
#synth Inhabited Nat

set_option trace.Meta.synthInstance true in
postprocess_traces hoist (minTimeMs 1) in
#synth Inhabited Nat

set_option trace.Meta.synthInstance true in
postprocess_traces hoist (minSelfTimeMs 0) >=> selfTime >=> countNodes in
#synth Inhabited Bool

set_option trace.Meta.synthInstance true in
postprocess_traces exposeSubtrees (ofClass `Meta.synthInstance.apply) in
#synth Inhabited Bool
