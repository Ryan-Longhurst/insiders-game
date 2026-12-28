/-
Audits every declaration of the project, not only the headline theorems listed in
`AxiomCheck.lean`. Run with `lake env lean ProofAudit.lean` after `lake build`.

Starting from all the declarations of the project, it follows every constant that is used,
through Mathlib and down to the axioms, visiting each one once. It fails if it meets an axiom other
than `propext`, `Classical.choice` and `Quot.sound`. A gap in a proof would appear as `sorryAx`,
and native computation as `Lean.ofReduceBool` or `Lean.trustCompiler`.
-/
import Insider

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut todo : Array Name := #[]
  let mut modules : Nat := 0
  for h : i in [0:env.header.moduleNames.size] do
    if (env.header.moduleNames[i]).getRoot == `Insider then
      modules := modules + 1
      todo := todo ++ env.header.moduleData[i]!.constNames
  let declarations := todo.size
  let mut theorems : Nat := 0
  for n in todo do
    if let some (.thmInfo _) := env.find? n then theorems := theorems + 1
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Array Name := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throwError "unknown constant {n}"
    if let .axiomInfo _ := c then
      axioms := axioms.push n
      unless allowed.contains n do throwError "the project depends on the axiom {n}"
    todo := todo ++ c.type.getUsedConstants
    if let some v := c.value? (allowOpaque := true) then todo := todo ++ v.getUsedConstants
    if let .inductInfo i := c then todo := todo ++ i.ctors.toArray
  if theorems < 121 then throwError "only {theorems} theorems were found"
  logInfo m!"audit passed: {modules} modules, {declarations} declarations of which {theorems} \
    are theorems, {seen.size} constants followed, axioms used: {axioms}"
