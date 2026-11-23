import Feit.AxiomGate
import Feit.SourceMixedExplicitNormalActionR10

open Lean Meta Elab Command

/- Only the two endpoint type displays omitted by the bounded graph32 printer.
No declaration body, value/axiom check, inventory or proof is repeated. -/
set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.proofs true
set_option pp.fullNames true
set_option pp.explicit false
set_option pp.all false
set_option pp.notation true

run_cmd do
  let declaration := `Feit.SourceMixedExplicitNormalActionR10.Linear.original_finite_common_cover
  liftTermElabM do
    let info ← getConstInfo declaration
    let rendered := (← Meta.ppExpr info.type).pretty 120
    if rendered.contains '⋯' then
      throwError "Truncated endpoint type display: {declaration}"
    logInfo m!"FEIT_GRAPH_COMPLETE_TYPE_BEGIN {declaration}\n{rendered}\nFEIT_GRAPH_COMPLETE_TYPE_END {declaration}"

run_cmd do
  let declaration := `Feit.SourceMixedExplicitNormalActionR10.Unitary.original_finite_common_cover
  liftTermElabM do
    let info ← getConstInfo declaration
    let rendered := (← Meta.ppExpr info.type).pretty 120
    if rendered.contains '⋯' then
      throwError "Truncated endpoint type display: {declaration}"
    logInfo m!"FEIT_GRAPH_COMPLETE_TYPE_BEGIN {declaration}\n{rendered}\nFEIT_GRAPH_COMPLETE_TYPE_END {declaration}"
