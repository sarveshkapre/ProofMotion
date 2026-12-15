import ProofMotion
import ProofMotion.Wire
import BrokenCircle
import MotionLab
import Lean.Util.CollectAxioms

/-! Inspect the complete set of theorem entries contributed by project modules,
including private and generated proofs. Traverse transitive dependencies
once for the whole set, including the definitions reached from proofs.
Standalone code-generator specializations are not theorems. -/
open Lean

set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  let mut combined : CollectAxioms.State := {}
  let mut total := 0
  let mut theorems := 0
  let mut modules := 0
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    if [`ProofMotion,`ProofMesh,`BrokenCircle,`MotionLab].contains mod.getRoot then
      let mut count := 0
      for info in data.constants do
        if info.isTheorem then
          let (_, state) := ((CollectAxioms.collect info.name).run env).run combined
          combined := state
          count := count + 1
      modules := modules + 1
      theorems := theorems + count
      total := total + data.constants.size
      IO.println s!"{mod}  declarations {data.constants.size}  theorem entries {count}"
  if modules < 30 || theorems < 120 then throwError "Missing project modules"
  let ax := combined.axioms.map toString
  IO.println s!"Total modules {modules}  declarations {total}  theorem entries {theorems}"
  IO.println s!"Axioms {ax}"
  for a in combined.axioms do
    if !([`propext,`Quot.sound,`Classical.choice].contains a) then
      throwError "Non-standard axiom {a}"
  IO.println "Axiom check passed"
