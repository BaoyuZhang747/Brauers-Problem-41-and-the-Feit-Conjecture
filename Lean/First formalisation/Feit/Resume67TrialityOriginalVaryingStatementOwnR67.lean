import Feit.AxiomGate
import Feit.TrialityOriginalVaryingStatementR67

/-! Audit a reflexive TYPE storage theorem, not the original trace equality.
TYPE contains a let-defined original proposition and equality of that Prop with itself.
All original parameters and inner hypotheses are inspected in one actual context. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option maxHeartbeats 200000
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  let declaration := `Feit.TrialityOriginalVaryingStatementR67.statement_representation_reflexive
  let info ← getConstInfo declaration
  let .thmInfo certificate := info
    | throwError "Expected the actual reflexive storage theorem"
  unless !info.isUnsafe && !info.isPartial do
    throwError "Unsafe or partial representation certificate"
  unless info.levelParams.isEmpty do
    throwError "Unexpected statement universe parameters: {info.levelParams}"
  let value := certificate.value
  unless value.getNumHeadLambdas == 22 do
    throwError "Expected exactly 22 actual initial VALUE lambdas"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_SELECTED_REPRESENTATION_THEOREM {declaration} levels={info.levelParams} initialLambdas={value.getNumHeadLambdas}"
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar} typeFVar={info.type.hasFVar} valueFVar={value.hasFVar} typeLooseBVar={info.type.hasLooseBVars} valueLooseBVar={value.hasLooseBVars}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar && !info.type.hasFVar && !value.hasFVar && !info.type.hasLooseBVars && !value.hasLooseBVars do
    throwError "Selected closed stored expression contains a placeholder or free variable"

feit_assert_module_axioms Feit.TrialityOriginalVaryingStatementR67
feit_report_type Feit.TrialityOriginalVaryingStatementR67.statement_representation_reflexive
#print Feit.TrialityOriginalVaryingStatementR67.statement_representation_reflexive

run_cmd do
  liftTermElabM do
    let cleanOpen (label : String) (e : Expr) : MetaM Unit := do
      unless !e.hasSorry && !e.hasSyntheticSorry && !e.hasMVar && !e.hasLooseBVars do
        throwError "Open expression contains a placeholder or loose variable: {label}"
      let lctx ← getLCtx
      if (e.find? fun sub => match sub with
          | .fvar id => !lctx.contains id
          | _ => false).isSome then
        throwError "Open expression contains a foreign free variable: {label}"
    let rec visitTail (fuel : Nat) (e : Expr) (hypotheses : Array Expr) : MetaM (Nat × Nat) := do
      match fuel with
      | 0 => throwError "Original proposition tail exceeded its 128-node bound"
      | fuel + 1 =>
        match e with
        | .forallE n t body bi =>
          cleanOpen "tail binder domain" t
          withLocalDecl n bi t fun x => do
            logInfo m!"FEIT_STATEMENT_TAIL_BINDER {n} : {t}"
            let counts ← visitTail fuel (body.instantiate1 x) (hypotheses.push x)
            return (counts.1 + 1, counts.2)
        | .letE n t value body nondep =>
          cleanOpen "tail context type" t
          cleanOpen "tail context value" value
          logInfo m!"FEIT_STATEMENT_CONTEXT {n} : {t} := {value}"
          withLetDecl n t value (nondep := nondep) fun x => do
            let counts ← visitTail fuel (body.instantiate1 x) hypotheses
            return (counts.1, counts.2 + 1)
        | .mdata _ body => visitTail fuel body hypotheses
        | _ =>
          unless e.isAppOfArity ``Eq 3 do
            throwError "Expected actual original terminal equality in extracted TYPE let-value"
          unless e.getAppArgs[0]!.isConstOf ``Complex do
            throwError "Expected actual original complex-valued Euler trace equality"
          cleanOpen "actual original terminal equality" e
          let eType ← inferType e
          unless ← isDefEq eType (mkSort .zero) do
            throwError "The original terminal equality is not a proposition"
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            if ← isDefEq hypothesisType e then
              throwError "Direct original conclusion hypothesis: {hypothesisType}"
            cleanOpen "post-comparison original hypothesis type" (← instantiateMVars hypothesisType)
          cleanOpen "post-comparison terminal equality" (← instantiateMVars e)
          cleanOpen "post-comparison terminal inferred type" (← instantiateMVars eType)
          logInfo m!"FEIT_STATEMENT_NO_DIRECT_CONCLUSION_PASS checkedInputs={hypotheses.size} initialInputs=22"
          logInfo m!"FEIT_SCALAR_EQUALITY_PASS {e.getAppArgs[0]!}"
          logInfo m!"FEIT_STATEMENT_CONCLUSION {e}"
          return (0, 0)
    let rec enterInitial (fuel remaining : Nat) (type value : Expr)
        (hypotheses : Array Expr) : MetaM Unit := do
      match fuel with
      | 0 => throwError "Initial TYPE/VALUE comparison exceeded its 64-node bound"
      | fuel + 1 =>
        match type, value with
        | .mdata _ body, _ => enterInitial fuel remaining body value hypotheses
        | _, .mdata _ body => enterInitial fuel remaining type body hypotheses
        | _, _ =>
          match remaining with
          | 0 =>
            unless hypotheses.size == 22 do
              throwError "Expected exactly 22 initial original parameters"
            let .letE storageName propSort originalTail certificateBody nondep := type
              | throwError "Expected the actual TYPE storage let after 22 parameters"
            unless propSort.isProp do
              throwError "Storage let domain is not literally Prop"
            unless certificateBody.isAppOfArity ``Eq 3 do
              throwError "Expected the actual outer reflexive equality"
            let certificateArgs := certificateBody.getAppArgs
            unless certificateArgs[0]!.isProp &&
                certificateArgs[1]! == mkBVar 0 && certificateArgs[2]! == mkBVar 0 do
              throwError "Outer equality must equate the storage-let proposition with itself"
            cleanOpen "extracted original TYPE let-value" originalTail
            let originalType ← inferType originalTail
            unless ← isDefEq originalType (mkSort .zero) do
              throwError "Extracted original proposition does not have type Prop"
            let proofType ← inferType value
            unless ← isDefEq proofType type do
              throwError "Stored certificate proof has a different type"
            cleanOpen "post-conversion extracted original proposition" (← instantiateMVars originalTail)
            cleanOpen "post-conversion original proposition type" (← instantiateMVars originalType)
            cleanOpen "post-conversion certificate type" (← instantiateMVars type)
            cleanOpen "post-conversion certificate proof" (← instantiateMVars value)
            cleanOpen "post-conversion certificate inferred type" (← instantiateMVars proofType)
            logInfo m!"FEIT_STORAGE_LET {storageName} nondep={nondep} domain={propSort}"
            withLetDecl storageName propSort originalTail (nondep := nondep) fun x => do
              logInfo m!"FEIT_STORAGE_REFLEXIVITY {certificateBody.instantiate1 x}"
            logInfo m!"FEIT_STATEMENT_INITIAL_COUNTS parameters={hypotheses.size}"
            logInfo m!"FEIT_STATEMENT_EXTRACTED_TYPE_VALUE {originalTail}"
            let (binders, contexts) ← visitTail 128 originalTail hypotheses
            logInfo m!"FEIT_STATEMENT_COUNTS initialBinders=22 tailBinders={binders} totalBinders={22 + binders} contexts={contexts}"
          | remaining + 1 =>
            match type, value with
            | .forallE n domain body bi, .lam vn valueDomain valueBody vbi =>
              unless bi == vbi do
                throwError "Initial TYPE/VALUE binder information mismatch at {n}/{vn}"
              cleanOpen "initial TYPE domain" domain
              cleanOpen "initial VALUE domain" valueDomain
              unless ← isDefEq domain valueDomain do
                throwError "Initial TYPE/VALUE domain mismatch at {n}/{vn}"
              cleanOpen "post-conversion TYPE domain" (← instantiateMVars domain)
              cleanOpen "post-conversion VALUE domain" (← instantiateMVars valueDomain)
              logInfo m!"FEIT_STATEMENT_INITIAL_BINDER {n} valueName={vn} : {domain}"
              withLocalDecl n bi domain fun x =>
                enterInitial fuel remaining (body.instantiate1 x)
                  (valueBody.instantiate1 x) (hypotheses.push x)
            | _, _ => throwError "Expected matching TYPE forall and VALUE lambda"
    let declaration := `Feit.TrialityOriginalVaryingStatementR67.statement_representation_reflexive
    let info ← getConstInfo declaration
    let .thmInfo certificate := info
      | throwError "Missing reflexive theorem for actual TYPE let-value audit"
    withOptions (fun options => options.setBool `pp.explicit false) do
      logInfo m!"FEIT_STATEMENT_EXTRACTED_TYPE_TELESCOPE_BEGIN {declaration}"
      enterInitial 64 22 info.type certificate.value #[]

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.TrialityOriginalVaryingStatementR67
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing inventory module {moduleName}"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing inventory data {moduleName}"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar && !info.type.hasFVar && !info.type.hasLooseBVars do
      throwError "Module closed type contains a placeholder or free variable: {declaration}"
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing complete-inventory value {declaration}"
    unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar && !value.hasFVar && !value.hasLooseBVars do
      throwError "Module closed value contains a placeholder or free variable: {declaration}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .defnInfo _ => "definition"
      | _ => "type"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
