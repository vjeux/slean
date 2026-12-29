import KernelDecide.Follow
import KernelDecide.Small
import KernelDecide.StepsK

/-! # What the machine for closed `Bool`s says is so

`engines/slean-kernel/src/rules/` (spec 014 FR111): a closed `Bool` that is compared with `true` is put into functions, each made of its term by the kernel's own steps, and these are run.
Whatever isn't known here goes back to the kernel, and of the answers only `true` counts. This is the proof that it's right.

**The theorem.** `decides` (`Decides.lean`): where every function is made by the rules (`Made`), a run that ends with the word for `Bool.true` says that the question equals `Bool.true`, in every
theory that has the laws of `Theory` (`Terms.lean`), if the question has a type there. "It has a type" and "they are definitionally equal", over right imports, is what's meant by such a theory.
That Lean's has these laws is known of it and isn't proved here; each law says where official Lean's own kernel rests on it. `decides_by_steps`: over every environment, a forged one too, the
kernel's steps lead from the question to `Bool.true`, both ways and in any part of a term.

**What holds the code to it.** Each file about the code has a table of the functions that it was read against (`cargo xtask proof-check --ties`). And `File.follow` (`Follow.lean`) is a checker
of what was written down of a question: the terms, the environment, the program and the run. It holds each function's code against its term once more, by the rules, does the run again,
instruction by instruction, and gives a proof of `File.IsTrue`, the theorem about this very question. `Tie.lean` runs it: on the programs of slean-kernel's test
`the_machine_is_the_proved_one`, and on every question that a check of all of Mathlib asks (`cargo xtask oracle decide-runs`).

**The files**, each on the ones before:
- the run: `Run.lean`, what the instructions do and what they keep true, copies of the heap among them
- the kernel's terms and steps, and its equality: `Terms.lean`. `Small.lean`: the steps don't allow everything, for `true` isn't `false`. `Steps.lean`, `StepsK.lean`: the steps as a function,
  by which `tests/decide-runs/Rules.lean` asks official Lean about them at random
- the maker, as rules: `Looks.lean`, `MakerSteps.lean`, `StepsRight.lean`, `Functions.lean`, `Values.lean`, `ValuesRight.lean`, `K.lean`, `Code.lean`, `Decides.lean`
- the maker once more, as a checker that's proved to keep to these: `Checks.lean`, `Table.lean`, `Slots.lean`, `Choices.lean` and those with `Check…` in their names
- the run once more, as a checker that's proved to be the first one: `Memory.lean`, `Words.lean`, `Objects.lean`, `Instruction.lean`, `InstructionRight.lean`, `Waiting.lean`, `Copies.lean`
- both, of what was written down: `Read.lean`, `Whole.lean`, `WholeRight.lean`, `Follow.lean`

**What isn't proved.** That official Lean's kernel, too, finds the question equal to `true`: it's asked, about the steps at random and about each of Mathlib's questions
(`tests/decide-runs`). And nothing is promised over a forged import, where a theorem means nothing to begin with; that slean answers there as Lean's kernel does is shown by asking, too
(`cargo xtask oracle checker-fuzz`). -/
