import Feit.AxiomGate
import Feit.SpecialLinearSkewProductImageR8

/-! Diagnostic only: one identified binder, original predicate/default transparency,
fresh local two-million-heartbeat command. No strict acceptance is produced. -/
open Lean Meta Elab Command

elab "feit_diagnose_single_firstimage_v1 " target:ident : command => do
  let declaration ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo target
  unless declaration == ``Feit.SpecialLinearSkewProductImageR8.firstImageAutomorphism_square do
    throwError "Unexpected diagnostic declaration: {declaration}"
  liftTermElabM do
    let info ← getConstInfo declaration
    IO.eprintln s!"FEIT_ISOLATED_TYPE_HASH {declaration} {info.type.hash}"
    forallTelescope info.type fun hypotheses conclusion => do
      let some hypothesis := hypotheses[17]?
        | throwError "Expected diagnostic binder index 17 is missing"
      let localDecl ← hypothesis.fvarId!.getDecl
      unless localDecl.userName == `hsigma0 do
        throwError "Unexpected diagnostic binder at 17: {localDecl.userName}"
      IO.eprintln s!"FEIT_ISOLATED_SELECTED {declaration} 17 {localDecl.userName} TOTAL {hypotheses.size}"
      let hypothesisType ← inferType hypothesis
      IO.eprintln s!"FEIT_ISOLATED_BEGIN {declaration} 17 {localDecl.userName}"
      if ← isDefEq hypothesisType conclusion then
        throwError "Feit direct-conclusion diagnostic rejected {declaration}: {hypothesisType}"
      IO.eprintln s!"FEIT_ISOLATED_FALSE {declaration} 17 {localDecl.userName}"

set_option stderrAsMessages false in
set_option maxHeartbeats 2000000 in
feit_diagnose_single_firstimage_v1 Feit.SpecialLinearSkewProductImageR8.firstImageAutomorphism_square
