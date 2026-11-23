import Feit.NormalBaseChosenCorrespondenceR33
import Lean

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms true
set_option pp.all false
set_option pp.explicit false
set_option pp.proofs false
set_option pp.fullNames true
set_option pp.funBinderTypes true

run_cmd do
  liftTermElabM do
    let info ← getConstInfo `Feit.NormalBaseChosenCorrespondenceR33.exists_induced_pair
    forallTelescope info.type fun hypotheses conclusion => do
      let mut aboveCount := 0
      for hypothesis in hypotheses do
        let localDeclaration ← hypothesis.fvarId!.getDecl
        if localDeclaration.userName == `hAbove then
          aboveCount := aboveCount + 1
          let proposition := localDeclaration.type.consumeMData
          unless proposition.isAppOfArity ``Exists 2 do
            throwError "Expected exact hAbove existential"
          logInfo m!"FEIT_NORMAL_HABOVE_MAP_TYPE: {proposition.getAppArgs[0]!}"
      unless aboveCount == 1 do
        throwError "Expected one actual hAbove binder; found {aboveCount}"
      let mut tail := conclusion.consumeMData
      for _ in [:4] do
        unless tail.isAppOfArity ``And 2 do
          throwError "Expected four original leading conclusion conjuncts"
        tail := tail.getAppArgs[1]!.consumeMData
      unless tail.isAppOfArity ``Exists 2 do
        throwError "Expected actual Xi existential"
      logInfo m!"FEIT_NORMAL_XI_TYPE: {tail.getAppArgs[0]!}"
      lambdaTelescope tail.getAppArgs[1]! fun witnesses afterXi => do
        unless witnesses.size == 1 do
          throwError "Expected one actual Xi witness"
        let psi := afterXi.consumeMData
        unless psi.isAppOfArity ``Exists 2 do
          throwError "Expected actual Psi existential"
        logInfo m!"FEIT_NORMAL_PSI_TYPE: {psi.getAppArgs[0]!}"
