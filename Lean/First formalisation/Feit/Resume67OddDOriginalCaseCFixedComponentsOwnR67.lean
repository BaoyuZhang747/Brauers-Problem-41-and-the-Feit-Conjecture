import Feit.AxiomGate
import Feit.OddDOriginalCaseCFixedComponentsR67

/-! Strict SAME original Case C dual fixed-component audit. Full public
TYPE/BODY and all33 domains/seven clauses are exposed. Every stored declaration
in the module is checked; no separate raw provider-use traversal is claimed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  let declaration := `Feit.OddDOriginalCaseCFixedComponentsR67.original_case_C_fixed_components
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing original C4 value"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar} typeFVar={info.type.hasFVar} valueFVar={value.hasFVar}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry &&
      !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar &&
      !info.type.hasFVar && !value.hasFVar do
    throwError "Original C4 serialized expression contains placeholder/free variable"

feit_assert_module_axioms Feit.OddDOriginalCaseCFixedComponentsR67
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalCaseCFixedComponentsR67.original_case_C_fixed_components
feit_report_type Feit.OddDOriginalCaseCFixedComponentsR67.original_case_C_fixed_components
#print Feit.OddDOriginalCaseCFixedComponentsR67.original_case_C_fixed_components

run_cmd do
  liftTermElabM do
    let declaration := `Feit.OddDOriginalCaseCFixedComponentsR67.original_case_C_fixed_components
    let info ← getConstInfo declaration
    forallTelescope info.type fun hypotheses conclusion => do
      unless hypotheses.size == 33 do
        throwError "Unexpected original C4 binder count {hypotheses.size}"
      withOptions (fun options => options.setBool `pp.explicit false) do
        for hypothesis in hypotheses do
          let hypothesisType ← inferType hypothesis
          logInfo m!"FEIT_TELESCOPE_BINDER {declaration} {hypothesis} : {hypothesisType}"
        logInfo m!"FEIT_TELESCOPE_CONCLUSION {declaration} {conclusion}"

run_cmd do
  liftTermElabM do
    let declaration := `Feit.OddDOriginalCaseCFixedComponentsR67.original_case_C_fixed_components
    let info ← getConstInfo declaration
    let rec visit (expr : Expr) (nf : Nat) : MetaM Unit := do
      if nf > 48 then throwError "Original C4 finite outer traversal exceeded"
      match expr with
      | .forallE name domain body binderInfo =>
        withLocalDecl name binderInfo domain fun x => do
          logInfo m!"FEIT_CASE_C_FIXED_DOMAIN {nf} {name}: {domain}"
          visit (body.instantiate1 x) (nf+1)
      | .letE .. => throwError "Unexpected public C4 let"
      | _ =>
        unless nf == 33 do throwError "Unexpected original C4 count {nf}"
        let mut tail := expr
        for i in [:7] do
          let clause ← if i+1 < 7 then do
            unless tail.isAppOfArity ``And 2 do throwError "Expected C4 conjunction {i}"
            let args := tail.getAppArgs
            tail := args[1]!
            pure args[0]!
          else pure tail
          if i == 1 then
            unless clause.isAppOf ``Commute do throwError "Expected derived word commutation"
          else if i == 5 then
            unless clause.isForall do throwError "Expected all-component fixedness iff"
          else
            unless clause.isAppOfArity ``Eq 3 do throwError "Expected C4 equality {i}"
          if i == 6 then
            let args := clause.getAppArgs
            unless args[1]!.isAppOf ``Nat.card do throwError "Expected fixed-subgroup cardinality"
            unless ← isDefEq args[2]! (mkNatLit 2) do throwError "Expected exact cardinality two"
          logInfo m!"FEIT_CASE_C_FIXED_RESULT clause{i}: {clause}"
        logInfo m!"FEIT_CASE_C_FIXED_COUNTS forall={nf} lets=0"
    withOptions (fun options => options.setBool `pp.explicit false) do visit info.type 0

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalCaseCFixedComponentsR67
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing C4 inventory module"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing C4 inventory data"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry &&
        !info.type.hasMVar && !info.type.hasFVar do
      throwError "Module TYPE contains placeholder/free variable: {declaration}"
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing stored C4 value: {declaration}"
    unless !value.hasSorry && !value.hasSyntheticSorry &&
        !value.hasMVar && !value.hasFVar do
      throwError "Module VALUE contains placeholder/free variable: {declaration}"
    logInfo m!"FEIT_STORED_VALUE_CHECKED {declaration}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .defnInfo _ => "definition"
      | _ => "type"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
