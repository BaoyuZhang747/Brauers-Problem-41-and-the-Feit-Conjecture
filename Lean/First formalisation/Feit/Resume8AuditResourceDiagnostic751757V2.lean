import Feit.AxiomGate
import Feit.SpecialLinearSkewProductImageR8

/-! Diagnostic only. The direct-conclusion predicate and transparency are
unchanged. V2 repairs only the local-declaration and IO logging APIs. -/
open Lean Meta Elab Command

elab "feit_diagnose_direct_comparisons_v2 " target:ident : command => do
  let declaration ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo target
  liftTermElabM do
    let info ← getConstInfo declaration
    forallTelescope info.type fun hypotheses conclusion => do
      let mut index := 0
      for hypothesis in hypotheses do
        let localDecl ← hypothesis.fvarId!.getDecl
        let hypothesisType ← inferType hypothesis
        IO.eprintln s!"FEIT_DIAGNOSTIC_BEGIN {declaration} {index} {localDecl.userName}"
        if ← isDefEq hypothesisType conclusion then
          throwError "Feit direct-conclusion diagnostic rejected {declaration}: {hypothesisType}"
        IO.eprintln s!"FEIT_DIAGNOSTIC_END {declaration} {index} {localDecl.userName}"
        index := index + 1
  IO.eprintln s!"FEIT_DIAGNOSTIC_COMPLETE {declaration}"

set_option maxHeartbeats 2000000 in
feit_diagnose_direct_comparisons_v2 Feit.SpecialLinearSkewProductImageR8.firstImageAutomorphism_square

set_option maxHeartbeats 2000000 in
feit_diagnose_direct_comparisons_v2 Feit.SpecialLinearSkewProductImageR8.head_square

set_option maxHeartbeats 2000000 in
feit_diagnose_direct_comparisons_v2 Feit.SpecialLinearSkewStrictWrapR8.wrap_square
