import Feit.AxiomGate
import Feit.OddDOriginalCaseCCoinvariantsR67

/-! Exact C1-C2 audit: two data definitions and two original conclusions;
all individual domains, two/four result clauses, primitive volume input type,
and unfiltered stored declaration inventory. No native replay of parents.
All TYPE/VALUE placeholder and free-variable flags are checked, including data.
-/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.OddDOriginalCaseCCoinvariantsR67.centreDifference,
      `Feit.OddDOriginalCaseCCoinvariantsR67.CentreCoinvariants,
      `Feit.OddDOriginalCaseCCoinvariantsR67.original_centre_frobenius,
      `Feit.OddDOriginalCaseCCoinvariantsR67.original_case_C_coinvariant_data] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar} typeFVar={info.type.hasFVar} valueFVar={value.hasFVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry &&
        !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar &&
        !info.type.hasFVar && !value.hasFVar do
      throwError "Selected serialized expression contains placeholder/free variable: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalCaseCCoinvariantsR67
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalCaseCCoinvariantsR67.original_centre_frobenius
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalCaseCCoinvariantsR67.original_case_C_coinvariant_data
feit_report_type Feit.OddDOriginalCaseCCoinvariantsR67.centreDifference
#print Feit.OddDOriginalCaseCCoinvariantsR67.centreDifference
feit_report_type Feit.OddDOriginalCaseCCoinvariantsR67.CentreCoinvariants
#print Feit.OddDOriginalCaseCCoinvariantsR67.CentreCoinvariants
feit_report_type Feit.OddDOriginalCaseCCoinvariantsR67.original_centre_frobenius
#print Feit.OddDOriginalCaseCCoinvariantsR67.original_centre_frobenius
feit_report_type Feit.OddDOriginalCaseCCoinvariantsR67.original_case_C_coinvariant_data
#print Feit.OddDOriginalCaseCCoinvariantsR67.original_case_C_coinvariant_data

run_cmd do
  liftTermElabM do
    for (declaration,expected) in #[
        (`Feit.OddDOriginalCaseCCoinvariantsR67.centreDifference,3),
        (`Feit.OddDOriginalCaseCCoinvariantsR67.CentreCoinvariants,3),
        (`Feit.OddDOriginalCaseCCoinvariantsR67.original_centre_frobenius,20),
        (`Feit.OddDOriginalCaseCCoinvariantsR67.original_case_C_coinvariant_data,22)] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        unless hypotheses.size == expected do
          throwError "Unexpected exact binder count at {declaration}: {hypotheses.size}"
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {declaration} {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {declaration} {conclusion}"
          if declaration == `Feit.OddDOriginalCaseCCoinvariantsR67.original_centre_frobenius ||
              declaration == `Feit.OddDOriginalCaseCCoinvariantsR67.original_case_C_coinvariant_data then
            let n : Nat := if declaration == `Feit.OddDOriginalCaseCCoinvariantsR67.original_centre_frobenius then 2 else 4
            let mut tail := conclusion
            for i in [:n] do
              let clause ← if i+1 < n then do
                unless tail.isAppOfArity ``And 2 do
                  throwError "Expected literal conjunction {declaration} clause{i}"
                let args := tail.getAppArgs
                tail := args[1]!
                pure args[0]!
              else pure tail
              unless clause.isAppOfArity ``Eq 3 do
                throwError "Expected exact equality clause {declaration} clause{i}"
              logInfo m!"FEIT_CASE_C_RESULT {declaration} clause{i}: {clause}"

run_cmd do
  for declaration in #[`Feit.OddDOriginalVolumeRelationsR59.OriginalVolumeInput,
      `Feit.OddDOriginalVolumeRelationsR59.OriginalVolumeInput.mk] do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry &&
        !info.type.hasMVar && !info.type.hasFVar do
      throwError "Primitive input TYPE has placeholder/free variable {declaration}"
    logInfo m!"FEIT_PRIMITIVE_INPUT_TYPE {declaration}: {info.type}"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalCaseCCoinvariantsR67
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing inventory module {moduleName}"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing inventory data {moduleName}"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry &&
        !info.type.hasMVar && !info.type.hasFVar do
      throwError "Module TYPE contains placeholder/free variable: {declaration}"
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing stored module value: {declaration}"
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
