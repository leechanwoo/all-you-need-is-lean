import Lean
import AllYouNeedIsLean

open Lean in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if !(`AllYouNeedIsLean).isPrefixOf name || !info.isTheorem then continue
    count := count + 1
    for ax in ← collectAxioms name do
      if ax == `propext || ax == `Quot.sound then continue
      throwError "{name} depends on unapproved axiom {ax}"
  if count == 0 then throwError "No project theorems found"
  logInfo m!"Axiom audit passed for {count} theorems"
