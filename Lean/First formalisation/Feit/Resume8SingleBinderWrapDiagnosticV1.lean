import Feit.AxiomGate
import Feit.SpecialLinearSkewProductImageR8

/-! Diagnostic only: one identified binder, original predicate/default transparency,
fresh local two-million-heartbeat command. No strict acceptance is produced. -/
open Lean Meta Elab Command

elab "feit_diagnose_single_wrap_v1 " target:ident : command => do
  let declaration ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo target
  unless declaration == ``Feit.SpecialLinearSkewStrictWrapR8.wrap_square do
    throwError "Unexpected diagnostic declaration: {declaration}"
  liftTermElabM do
    let info ← getConstInfo declaration
    IO.eprintln s!"FEIT_ISOLATED_TYPE_HASH {declaration} {info.type.hash}"
    forallTelescope info.type fun hypotheses conclusion => do
      let some hypothesis := hypotheses[20]?
        | throwError "Expected diagnostic binder index 20 is missing"
      let localDecl ← hypothesis.fvarId!.getDecl
      unless localDecl.userName == `hpower do
        throwError "Unexpected diagnostic binder at 20: {localDecl.userName}"
      IO.eprintln s!"FEIT_ISOLATED_SELECTED {declaration} 20 {localDecl.userName} TOTAL {hypotheses.size}"
      let hypothesisType ← inferType hypothesis
      IO.eprintln s!"FEIT_ISOLATED_BEGIN {declaration} 20 {localDecl.userName}"
      if ← isDefEq hypothesisType conclusion then
        throwError "Feit direct-conclusion diagnostic rejected {declaration}: {hypothesisType}"
      IO.eprintln s!"FEIT_ISOLATED_FALSE {declaration} 20 {localDecl.userName}"

set_option stderrAsMessages false in
set_option maxHeartbeats 2000000 in
feit_diagnose_single_wrap_v1 Feit.SpecialLinearSkewStrictWrapR8.wrap_square
