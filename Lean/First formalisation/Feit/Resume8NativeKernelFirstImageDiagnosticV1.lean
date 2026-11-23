import Feit.AxiomGate
import Feit.SpecialLinearSkewProductImageR8

/-! Root-authorized diagnostic only. Native kernel conversion is not the
unchanged MetaM gate, and this file produces no strict acceptance. -/
open Lean Meta Elab Command

elab "feit_diagnose_native_kernel_firstimage_v1 " target:ident : command => do
  let declaration ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo target
  unless declaration == ``Feit.SpecialLinearSkewProductImageR8.firstImageAutomorphism_square do
    throwError "Unexpected diagnostic declaration: {declaration}"
  liftTermElabM do
    let info ← getConstInfo declaration
    unless info.type.hash == 1956134143 do
      throwError "Unexpected diagnostic type hash: {info.type.hash}"
    if info.type.hasExprMVar || info.type.hasLevelMVar then
      throwError "Metavariable in diagnostic declaration type"
    forallTelescope info.type fun hypotheses conclusion => do
      unless hypotheses.size == 19 do
        throwError "Unexpected diagnostic telescope size: {hypotheses.size}"
      let some hypothesis := hypotheses[17]?
        | throwError "Expected diagnostic binder index 17 is missing"
      let selected ← hypothesis.fvarId!.getDecl
      unless selected.userName == `hsigma0 do
        throwError "Unexpected diagnostic binder at 17: {selected.userName}"
      let hypothesisType ← inferType hypothesis
      if hypothesisType.hasExprMVar || hypothesisType.hasLevelMVar ||
          conclusion.hasExprMVar || conclusion.hasLevelMVar then
        throwError "Metavariable in diagnostic comparison expressions"
      let lctx ← getLCtx
      for localDecl in lctx do
        if localDecl.type.hasExprMVar || localDecl.type.hasLevelMVar then
          throwError "Metavariable in local type: {localDecl.userName}"
        if let some value := localDecl.value? (allowNondep := true) then
          if value.hasExprMVar || value.hasLevelMVar then
            throwError "Metavariable in local value: {localDecl.userName}"
      let env ← getEnv
      IO.eprintln s!"FEIT_NATIVE_KERNEL_BEGIN {declaration} 17 {selected.userName} TOTAL {hypotheses.size} TYPE_HASH {info.type.hash} CLOSED_CONTEXT_CHECKED"
      match Kernel.isDefEq env lctx hypothesisType conclusion with
      | .error ex =>
        throwError "Native kernel diagnostic FAILED for {declaration}: {ex.toMessageData (← getOptions)}"
      | .ok true =>
        throwError "Native kernel diagnostic found direct conclusion: {declaration}"
      | .ok false =>
        IO.eprintln s!"FEIT_NATIVE_KERNEL_FALSE {declaration} 17 {selected.userName} DIAGNOSTIC_ONLY"

set_option stderrAsMessages false
set_option maxHeartbeats 2000000
feit_diagnose_native_kernel_firstimage_v1 Feit.SpecialLinearSkewProductImageR8.firstImageAutomorphism_square
