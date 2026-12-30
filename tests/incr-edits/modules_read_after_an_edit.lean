import Lean
-- spec 017 FR54: a module's constants and their names, and what else it names, wait in its file until somebody reads them,
-- and a snapshot says of each such array what it stands for. The edited command reads them all from there.
open Lean

def before := 1

run_cmd
  let env ← getEnv
  let mut constants := 0
  let mut others := 0
  let mut wrong : Nat := 0
  for m in env.header.moduleData do
    constants := constants + m.constants.size
    others := others + m.extraConstNames.size
    for n in m.constNames, c in m.constants do
      if n != c.name then wrong := wrong + 1
  logInfo m!"first: {constants} constants, {others} other names, {wrong} of another name, {env.constants.map₁.size} in all"

theorem after : before = 1 := rfl
-- incr-edits: next version (spliced)
import Lean
-- spec 017 FR54: a module's constants and their names, and what else it names, wait in its file until somebody reads them,
-- and a snapshot says of each such array what it stands for. The edited command reads them all from there.
open Lean

def before := 1

run_cmd
  let env ← getEnv
  let mut constants := 0
  let mut others := 0
  let mut wrong : Nat := 0
  for m in env.header.moduleData do
    constants := constants + m.constants.size
    others := others + m.extraConstNames.size
    for n in m.constNames, c in m.constants do
      if n != c.name then wrong := wrong + 1
  logInfo m!"then: {constants} constants, {others} other names, {wrong} of another name, {env.constants.map₁.size} in all"

theorem after : before = 1 := rfl
