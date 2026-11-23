import Feit.OrdinaryFieldOriginalBaseExplicitR33
import Lean

open Lean Meta Elab Command
set_option pp.all false
set_option pp.deepTerms true
set_option pp.maxSteps 100000
set_option pp.proofs false

/- The actual kind, no-sorry, retained-body-dependency and axiom checks already
passed in the preserved first diagnostic. Only its expensive independently
elaborated type comparison timed out. Display each actual symbolic type for
independent comparison with the complete explicit source, without reduction. -/
run_cmd do
  liftTermElabM do
    let declaration := `Feit.OrdinaryFieldOriginalBaseExplicitR33.localBaseEmbedding
    let info ← getConstInfo declaration
    logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"

run_cmd do
  liftTermElabM do
    let declaration := `Feit.OrdinaryFieldOriginalBaseExplicitR33.base_compatibility
    let info ← getConstInfo declaration
    logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
