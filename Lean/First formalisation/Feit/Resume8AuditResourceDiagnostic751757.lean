import Feit.AxiomGate
import Feit.SpecialLinearSkewProductImageR8

/-! Diagnostic only: the unchanged direct-conclusion predicate, with immediate
binder progress messages. This is not an alternate acceptance gate. -/
open Lean Meta Elab Command

elab "feit_diagnose_direct_comparisons " target:ident : command => do
  let declaration ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo target
  liftTermElabM do
    let info ← getConstInfo declaration
    forallTelescope info.type fun hypotheses conclusion => do
      let mut index := 0
      for hypothesis in hypotheses do
        let localDecl ← getLocalDecl hypothesis.fvarId!
        let hypothesisType ← inferType hypothesis
        liftIO <| IO.eprintln s!"FEIT_DIAGNOSTIC_BEGIN {declaration} {index} {localDecl.userName}"
        if ← isDefEq hypothesisType conclusion then
          throwError "Feit direct-conclusion diagnostic rejected {declaration}: {hypothesisType}"
        liftIO <| IO.eprintln s!"FEIT_DIAGNOSTIC_END {declaration} {index} {localDecl.userName}"
        index := index + 1
  liftIO <| IO.eprintln s!"FEIT_DIAGNOSTIC_COMPLETE {declaration}"

set_option maxHeartbeats 2000000 in
feit_diagnose_direct_comparisons Feit.SpecialLinearSkewProductImageR8.firstImageAutomorphism_square

set_option maxHeartbeats 2000000 in
feit_diagnose_direct_comparisons Feit.SpecialLinearSkewProductImageR8.head_square

set_option maxHeartbeats 2000000 in
feit_diagnose_direct_comparisons Feit.SpecialLinearSkewStrictWrapR8.wrap_square
