import Lean
import Contracts

open Lean in
run_cmd do
  let env ← getEnv
  let mut audited : NameSet := {}
  let mut count : Nat := 0
  let mut modules : NameSet := {}
  for moduleName in env.header.moduleNames do
    if (`AllYouNeedIsLean).isPrefixOf moduleName || (`Contracts).isPrefixOf moduleName then
      modules := modules.insert moduleName
      logInfo m!"AUDIT_MODULE {moduleName}"
  for (name, info) in env.constants.toList do
    let project := match env.getModuleIdxFor? name with
      | some idx => modules.contains env.header.moduleNames[idx.toNat]!
      | none => (`AllYouNeedIsLean).isPrefixOf name
    if !project then continue
    if info.isAxiom then throwError "project axiom: {name}"
    if !info.isTheorem then continue
    for ax in ← collectAxioms name do
      if ax == `propext || ax == `Quot.sound then continue
      throwError "{name} depends on unapproved axiom {ax}"
    count := count + 1
    audited := audited.insert name
  let required ← IO.FS.readFile "policy/required.txt"
  if required.trimAscii.isEmpty then throwError "empty audit policy"
  for line in required.splitOn "\n" do
    unless line.isEmpty do
      let name := (`AllYouNeedIsLean).append line.toName
      unless audited.contains name do throwError "missing audit target: {name}"
  logInfo m!"Axiom audit passed for {count} theorems"
